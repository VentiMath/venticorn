"""Fresh compact certificates can use only previously verified imports."""

import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cloud import proof_library
from cloud.catalog import split
from cloud.compact import Compact
from cloud.dependency_plan import build_plan
from cloud.proof_library import Library, ProofError, ProverTimeout, _check_replacement


class ReportTests(TestCase):
    def setUp(self):
        self.name = "top100.theorem_001_example"
        self.modules = frozenset({"prelude", self.name})
        self.good = dict(id=1, checks={self.name: 2}, imports_reused=0)
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def invoke(self):
        _check_replacement("worker", self.root, self.modules, "scope", self.name, 2)

    def test_candidate_protocol_rejects_wrong_count_or_failed_process(self):
        def run(command, **options):
            self.assertEqual(command, ["search", "--cloud-candidate", self.name, "2"])
            self.assertEqual(options["cwd"], self.root)
            self.assertTrue(options["check"])
            self.assertEqual(options["timeout"], 30)
            options["stdout"].write(f"VENTICORN_CANDIDATE {self.name} 1\n".encode())

        for effect, error in (
            (run, ProofError),
            (subprocess.CalledProcessError(1, "search"), ProofError),
            (subprocess.TimeoutExpired("search", 30), ProverTimeout),
        ):
            with patch("subprocess.run", side_effect=effect) as proc:
                with self.assertRaises(error):
                    proof_library._candidate("search", self.root, self.name, 2)
                proc.assert_called_once()

    def test_terminal_timeout_must_match_the_requested_search(self):
        marker = f"VENTICORN_CANDIDATE_TIMEOUT {self.name} 2\n".encode()
        (self.root / "candidate.jsonl").write_bytes(b"partial")
        for report, expected in (
            (b"retry\n" + marker, ProverTimeout),
            (marker.replace(b" 2\n", b" 3\n"), ProofError),
            (marker.replace(b"example", b"other"), ProofError),
            (marker + b"unexpected\n", ProofError),
            (b"x" * 65536 + b"\n" + marker, ProofError),
        ):

            def fail(command, **options):
                options["stdout"].write(report)
                raise subprocess.CalledProcessError(1, command)

            with self.subTest(report=report[:80]), patch(
                "subprocess.run", side_effect=fail
            ):
                with self.assertRaises(ProofError) as error:
                    proof_library._candidate("search", self.root, self.name, 2)
                self.assertIs(type(error.exception), expected)

    def test_one_frame_and_exact_response(self):
        def run(command, **options):
            self.assertEqual(command, ["worker", "serve"])
            self.assertTrue(options["check"])
            self.assertEqual(options["timeout"], 30)
            self.assertEqual(options["input"].count(b"\n"), 1)
            request = json.loads(options["input"])
            self.assertEqual(request["contexts"], dict.fromkeys(self.modules, "scope"))
            self.assertEqual(request["root"], str(self.root.resolve()))
            self.assertEqual(request["targets"], self.good["checks"])
            options["stdout"].write(self.report(self.good))

        with patch("subprocess.run", side_effect=run) as proc:
            self.invoke()
            proc.assert_called_once()

    def report(self, fields):
        return b"VENTICORN_REPLAY " + json.dumps(fields).encode() + b"\n"

    def test_invalid_report_fails_without_retry(self):
        ok = self.report(self.good)
        for response in (
            b"",
            ok + ok,
            ok[:-1],
            ok + b"extra\n",
            ok.replace(b'"id": 1', b'"id": 1, "id": 1'),
            self.report(dict(self.good, id=True)),
            self.report(dict(self.good, checks={self.name: 2.0})),
            self.report(dict(self.good, imports_reused=False)),
            self.report(dict(self.good, imports_reused=1)),
            self.report(dict(self.good, checks={self.name: 1})),
            self.report(dict(self.good, checks={self.name: 2, "extra": 1})),
        ):
            with self.subTest(response=response):

                def run(command, **options):
                    options["stdout"].write(response)

                with patch("subprocess.run", side_effect=run) as proc:
                    with self.assertRaises(ProofError):
                        self.invoke()
                    proc.assert_called_once()

    def test_failed_process_and_timeout(self):
        for fault, error in (
            (subprocess.CalledProcessError(1, "worker"), ProofError),
            (subprocess.TimeoutExpired("worker", 30), ProverTimeout),
        ):
            with patch("subprocess.run", side_effect=fault):
                with self.assertRaises(error):
                    self.invoke()


@skipUnless(
    all(
        os.getenv(key)
        for key in (
            "VENTICORN_TEST_ZIP",
            "VENTICORN_TEST_CATALOG",
            "VENTICORN_CHECKER",
            "VENTICORN_REPLAY",
        )
    ),
    "needs compact project, catalog and both binaries",
)
class ReplacementTests(TestCase):
    def test_verified_imports_only_and_bad_generated_proof(self):
        data = Path(os.environ["VENTICORN_TEST_ZIP"]).read_bytes()
        meta = json.loads(Path(os.environ["VENTICORN_TEST_CATALOG"]).read_bytes())
        checker = os.environ["VENTICORN_CHECKER"]
        edges = {}
        with TemporaryDirectory() as work:
            root = Path(work)
            Library(data, checker, meta).unpack(root)
            plan = build_plan(root, checker, source_edges=edges)
        index, blobs = split(data, meta, plan=plan)
        index["imports"] = edges
        lib = Compact(index, checker, lambda keys: {k: blobs[k] for k in keys}).select(
            number=69
        )
        replay = proof_library._check_replacement
        candidate = proof_library._candidate
        worker = os.getenv("VENTICORN_CANDIDATE")

        def search(exe, root, target, count):
            self.assertTrue(lib._verified)
            self.assertEqual(exe, worker)
            self.assertFalse(
                (root / "src/top100/certs" / (target.split(".")[1] + ".jsonl")).exists()
            )

            def snapshot():
                return {
                    p: p.read_bytes()
                    for p in root.rglob("*")
                    if p.is_file() and p.name != "candidate.jsonl"
                }

            before = snapshot()
            rows = candidate(exe, root, target, count)
            self.assertEqual(before, snapshot())
            return rows

        calls = patch.object(proof_library, "_candidate", side_effect=search)
        fresh = calls.start()
        self.addCleanup(calls.stop)
        with patch.object(proof_library, "_check_replacement", wraps=replay) as actual:
            with patch.object(
                lib, "_replay", side_effect=ProofError("unverified base")
            ):
                with self.assertRaisesRegex(ProofError, "unverified base"):
                    lib.prove(69)
            actual.assert_not_called()
            fresh.assert_not_called()
            for reused in (False, True):
                result = lib.prove(69)
                self.assertEqual(result["base_reused"], reused)
                self.assertEqual(result["searches"], result["module_checked"])
                self.assertGreater(result["searches"], 0)
            self.assertEqual(actual.call_count, 2)
            self.assertEqual(fresh.call_count, 2 if worker else 0)

        def corrupt(helper, clean, modules, digest, target, count):
            self.assertEqual(digest, lib.catalog()["sha256"])
            cert = (
                clean
                / "src/top100/certs/theorem_069_greatest_common_divisor_algorithm.jsonl"
            )
            rows = [json.loads(row) for row in cert.read_bytes().splitlines()]
            self.assertTrue(rows[-1]["p"])
            rows[-1]["p"] = [{"c": "false"}]
            cert.write_text("".join(json.dumps(r) + "\n" for r in rows))
            replay(helper, clean, modules, digest, target, count)

        with patch.object(
            proof_library, "_check_replacement", side_effect=corrupt
        ) as actual:
            with self.assertRaises(ProofError):
                lib.prove(69)
            actual.assert_called_once()
        fresh.reset_mock()
        with patch.dict(os.environ, VENTICORN_REPLAY=""):
            with patch.object(lib, "_replay", wraps=lib._replay) as ordinary:
                result = lib.prove(69)
                ordinary.assert_called_once()
                self.assertTrue(result["base_reused"])
                fresh.assert_not_called()
