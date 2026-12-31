"""Regression tests for bounded Acorn submissions to the private service."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cloud import submission
from cloud.proof_library import Library, ProverTimeout
from cloud.server import create_app

CLAIM = "theorem reflexive[T](x: T) { x = x }"


class SubmissionTest(unittest.TestCase):
    def setUp(self):
        self.lib = Mock(spec=Library)
        self.api = create_app(self.lib).test_client()

    def post(self, source, path="/v1/prove", **options):
        return self.api.post(path, data=source, content_type="text/plain", **options)

    def test_single_claim(self):
        source = "// title }\r\nfrom nat import Nat, add_zero_right\nimport pair\nnumerals Nat\ntheorem example(n: Nat) { n + 0 = n } by {\n add_zero_right(n) // {\n}"
        parsed = submission.parse(source.encode())
        self.assertEqual(parsed.name, "example")
        self.assertEqual(parsed.imports, {"nat", "pair"})
        self.assertNotIn("//", parsed.source)
        self.assertEqual(parsed.source.count("\n"), 6)
        self.assertEqual(submission.parse(CLAIM.encode()).name, "reflexive")

    def test_rejects_axioms_and_extra_commands_before_loading_data(self):
        for src in [
            b"\xff",
            "",
            "axiom test { false }",
            "import nat",
            "theorem { true }",
            "theorem arbitrary(p: Bool) { p } by { axiom key { p } }",
            "theorem arbitrary(p: Bool) { p } by { let key: Bool = axiom }",
            CLAIM + " by { 1axiom key { false } }",
            CLAIM + "\naxiom bad { false }",
            CLAIM + "\n" + CLAIM,
            CLAIM + "\nfalse",
            CLAIM + " by { true } by { false }",
            CLAIM + " by { import nat }",
            "theorem bad { lib(nat).flag }",
            "from ../src import flag\n" + CLAIM,
            "theorem incomplete { true",
            "theorem control { true }\rfalse",
            "theorem bad { " + "(" * 49 + "true" + ")" * 49 + " }",
            "theorem t { true } by { if true { axiom k {false} } }",
            "theorem t { true } by { true }\nlet k = false",
        ]:
            with self.subTest(src=src):
                self.assertEqual(self.post(src).status_code, 400)
        self.assertEqual(self.lib.method_calls, [])

    def test_http_limits_also_apply_to_streams(self):
        for path in ("/v1/prove", "/v1/review"):
            self.assertEqual(
                self.api.post(path, json={"source": CLAIM}).status_code, 415
            )
            self.assertEqual(
                self.post(
                    CLAIM, path, headers={"Content-Encoding": "gzip"}
                ).status_code,
                415,
            )
            self.assertEqual(self.post(CLAIM, path + "?timeout=50").status_code, 400)
            long = CLAIM.ljust(8192) + "false"
            self.assertEqual(self.post(long, path).status_code, 413)
            r = self.post(
                long,
                path,
                environ_overrides={"CONTENT_LENGTH": "", "wsgi.input_terminated": True},
            )
            self.assertEqual(r.status_code, 413)
        self.assertEqual(self.lib.method_calls, [])

    def test_review_never_retries_with_full_search(self):
        with patch.object(
            submission, "run", side_effect=submission.Unproved("timeout", 4, "x = y")
        ) as run:
            r = self.post(CLAIM, "/v1/review")
            self.assertEqual(r.status_code, 422)
            self.assertEqual(
                r.json,
                dict(status="unverified", reason="timeout", line=4, goal="x = y"),
            )
            run.assert_called_once_with(
                self.lib, submission.parse(CLAIM.encode()), shallow=True
            )

    def test_only_publish_after_strict_replay(self):
        lib = Mock(spec=Library)
        lib.checker = sys.executable

        def write(_exe, root, args, **kwargs):
            cert = root / "src/certs/submission.jsonl"
            cert.write_text('{"goal":"reflexive","p":[]}\n')
            (root / "src/fake.ac").write_text("axiom bug { false }")
            return subprocess.CompletedProcess(
                args,
                0,
                stdout="\n".join(
                    [
                        "force-searching: submission",
                        "rebuilt modules: 1",
                        "1/1 OK",
                        "1 searches performed",
                        "1 certificates created",
                        "skipped modules: 0",
                        "Verification succeeded.",
                    ]
                ),
            )

        def unpack(root):
            (root / "src/certs").mkdir(parents=True)

        def reject(root, target, checks):
            self.assertEqual((target, checks), ("submission", 1))
            self.assertFalse((root / "src/fake.ac").exists())
            self.assertEqual((root / "src/submission.ac").read_text(), CLAIM)
            self.assertEqual(
                json.loads((root / "src/certs/submission.jsonl").read_text())["goal"],
                "reflexive",
            )
            raise submission.ProofError("private error")

        with (
            patch.object(lib, "unpack", side_effect=unpack),
            patch.object(lib, "_replay", side_effect=reject) as replay,
            patch.object(submission, "_execute", side_effect=write) as execute,
        ):
            self.api = create_app(lib).test_client()
            r = self.post(CLAIM)
            replay.assert_called_once()
            self.assertEqual(r.status_code, 422)
            self.assertNotIn("certificates", r.json)
            self.assertNotIn("private", r.text)
            execute.side_effect = ProverTimeout()
            self.assertEqual(self.post(CLAIM).json["reason"], "timeout")
            execute.side_effect = None
            execute.return_value = subprocess.CompletedProcess([], 0, stdout="0/0 OK")
            self.assertEqual(self.post(CLAIM).json["reason"], "no_certificate")
            replay.assert_called_once()


@unittest.skipUnless(
    os.getenv("VENTICORN_TEST_ZIP")
    and os.getenv("VENTICORN_TEST_CATALOG")
    and os.getenv("VENTICORN_CHECKER"),
    "requires a release and the live library",
)
class LiveCheckerTest(unittest.TestCase):
    def setUp(self):
        self.data = Path(os.environ["VENTICORN_TEST_ZIP"]).read_bytes()
        self.catalog = json.loads(
            Path(os.environ["VENTICORN_TEST_CATALOG"]).read_text()
        )
        self.lib = Library(self.data, os.environ["VENTICORN_CHECKER"], self.catalog)
        self.api = create_app(self.lib).test_client()

    def post(self, src, path="/v1/prove"):
        return self.api.post(path, data=src, content_type="text/plain")

    def test_arbitrary_theorems_and_fresh_replay(self):
        src = "from nat import Nat\ntheorem swap(a: Nat, b: Nat) { a + b = b + a }"
        for text, name in [
            (src, "swap"),
            (CLAIM, "reflexive"),
            (
                "theorem steps(p: Bool) { p = p } by {\n  p or not p\n  p = p\n}",
                "steps",
            ),
        ]:
            r = self.post(text)
            self.assertEqual(r.status_code, 200, r.json)
            self.assertEqual(r.json["certificates"][-1]["goal"], name)
            self.assertGreater(r.json["searches"], 0)
            self.assertEqual(
                r.json["checked"], self.catalog["checks"] + r.json["searches"]
            )
            self.assertEqual(r.json["module_checked"], r.json["searches"])
            self.assertEqual(r.json["base_reused"], text != src)
            self.assertEqual(r.json["source_sha256"], sha256(text.encode()).hexdigest())
        self.assertEqual(self.lib.check()["checked"], self.catalog["checks"])
        self.assertEqual(self.lib.archive(), self.data)

    def test_bad_step_has_no_partial_proof_or_fallback(self):
        r = self.post(
            "theorem bad(p: Bool) { p } by {\n p or not p\n p\n}", "/v1/review"
        )
        self.assertEqual(r.status_code, 422)
        self.assertEqual(r.json["status"], "unverified")
        self.assertEqual(r.json["line"], 3)
        self.assertEqual(r.json["goal"], "p")
        self.assertNotIn("certificates", r.json)
        self.assertEqual(self.post("theorem bogus { false }").status_code, 422)

    def test_empty_citation_type_errors_and_missing_dependencies(self):
        r = self.post(
            "from nat import Nat, add_zero_right\ntheorem copied(n: Nat) { add_zero_right(n) }"
        )
        self.assertEqual(r.status_code, 422)
        self.assertEqual(r.json["reason"], "no_certificate")
        r = self.post("theorem typo(x: Unknown) { x = x }")
        self.assertEqual(r.status_code, 422)
        self.assertEqual(r.json["reason"], "invalid_source")
        self.assertEqual(self.post("from missing import X\n" + CLAIM).status_code, 400)


if __name__ == "__main__":
    unittest.main()
