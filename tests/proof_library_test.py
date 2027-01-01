"""Offline tests. Set VENTICORN_TEST_ZIP and VENTICORN_CHECKER for release checks."""

import hashlib
import io
import os
import json
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, patch
from zipfile import ZipFile, ZIP_DEFLATED

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from cloud.proof_library import (
    Library,
    ProofError,
    client,
    validate,
    MAX_FILE_BYTES,
)
from cloud.catalog import (
    LiveCatalog,
    encode,
    DOMAIN,
    DOCUMENT,
    split,
    assemble,
    read_parts,
    PART_LIMIT,
    SHARED,
)
from cloud.publish import publish, describe, commit, ensure_extension
from cloud.server import create_app


class LibraryTest(unittest.TestCase):
    def test_only_full_replay_has_a_longer_deadline(self):
        data = b"verified"
        meta = dict(
            bytes=len(data),
            sha256=hashlib.sha256(data).hexdigest(),
            theorems=[],
            checks=10,
            implementations=2,
        )
        library = Library(data, sys.executable, meta)
        with patch("cloud.proof_library._execute") as execute, patch(
            "cloud.proof_library._confirm"
        ):
            library._replay(Path("."))
            library._replay(Path("."), "submission", 1)
            library._replay(
                Path("."), "top100.theorem_069_greatest_common_divisor_algorithm", 8
            )
            self.assertEqual(
                [c.kwargs["timeout"] for c in execute.call_args_list], [45, 30, 30]
            )
            self.assertEqual(
                [c.kwargs["submitted"] for c in execute.call_args_list],
                [False, True, False],
            )

    def test_small_files_are_limited_by_bytes_instead_of_count(self):
        from cloud.publish import package

        with TemporaryDirectory() as tmp, TemporaryDirectory() as dest:
            root = Path(tmp)
            (root / "src/top100/certs").mkdir(parents=True)
            (root / "acorn.toml").write_text("project_format_version = 27\n")
            (root / "src/top100/theorem_001_test.ac").write_text(
                "theorem top100_001_test { true }"
            )
            (root / "src/top100/certs/theorem_001_test.jsonl").write_text(
                '{"goal":"top100_001_test","p":[]}\n'
            )
            (root / "src/certs").mkdir()
            for i in range(400):
                (root / f"src/m{i}.ac").touch()
                (root / f"src/certs/m{i}.jsonl").touch()
            data = package(root)
            meta = describe(data, {1: "Test"})
            Library(data, sys.executable, meta).unpack(Path(dest))
            self.assertEqual(meta["implementations"], 401)

    def test_shared_pages_preserve_interleaved_zip_records(self):
        buf = io.BytesIO()
        with ZipFile(buf, "w") as z:
            z.writestr("src/left.ac", b"a" * (PART_LIMIT + 1))
            z.writestr("src/top100/theorem_023_example.ac", b"example")
            z.writestr("src/right.ac", b"b" * PART_LIMIT)
        data = buf.getvalue()
        meta = dict(bytes=len(data), sha256=hashlib.sha256(data).hexdigest())
        index, parts = split(data, meta)
        self.assertEqual(set(parts), {"shared", "shared1", "shared2", "t023", "layout"})
        self.assertEqual(len(parts["shared1"]), PART_LIMIT)
        self.assertTrue(all(len(blob) <= PART_LIMIT for blob in parts.values()))
        db = Mock()
        db.get_all.return_value = documents(parts)
        fetched = read_parts(Mock(), db, index, {})
        self.assertEqual(assemble(index, fetched), data)
        db.get_all.return_value = documents({**parts, "shared1": b"changed"})
        with self.assertRaises(ProofError):
            read_parts(Mock(), db, index, {})
        with self.assertRaises(ProofError):
            read_parts(Mock(), db, dict(parts={f"shared{len(SHARED)}": "invalid"}), {})
        self.assertEqual(db.get_all.call_count, 2)

    def test_expansion_is_bounded_per_file_before_extraction(self):
        from cloud.publish import package

        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            with (root / "LICENSE").open("wb") as output:
                output.truncate(MAX_FILE_BYTES + 1)
            with self.assertRaisesRegex(ProofError, "Invalid project file"):
                package(root)

    def test_unsafe_compression_is_rejected_before_any_write(self):
        buf = io.BytesIO()
        with ZipFile(buf, "w", compression=ZIP_DEFLATED) as z:
            z.writestr("LICENSE", b"ok")
            z.writestr("src/oversized.ac", b" " * (256 * 1024))
        data = buf.getvalue()
        with self.assertRaisesRegex(ProofError, "Unsafe archive entry"):
            describe(data, {})
        catalog = dict(
            bytes=len(data), sha256=hashlib.sha256(data).hexdigest(), theorems=[]
        )
        with TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(ProofError, "Unsafe archive entry"):
                Library(data, sys.executable, catalog).unpack(Path(tmp))
            self.assertEqual(list(Path(tmp).iterdir()), [])

    def test_only_successful_full_checks_are_reused(self):
        data = b"immutable"
        catalog = dict(
            bytes=len(data),
            sha256=hashlib.sha256(data).hexdigest(),
            theorems=[],
            checks=1,
        )
        library = Library(data, sys.executable, catalog)
        with patch.object(library, "unpack"), patch.object(
            library, "_replay", side_effect=[ProofError(), None, ProofError(), None]
        ) as replay:
            with self.assertRaises(ProofError):
                library._ensure_verified()
            self.assertFalse(library._ensure_verified())
            self.assertTrue(library._ensure_verified())
            with self.assertRaises(ProofError):
                library.check()
            self.assertFalse(library._ensure_verified())
            self.assertEqual(replay.call_count, 4)

    def test_configuration_fails_closed(self):
        with patch.dict(os.environ, {"FIRESTORE_EMULATOR_HOST": "other:8080"}):
            for project in ("ventimath", "demo-venticorn"):
                with self.assertRaises(ValueError):
                    client(project)
        with patch.dict(os.environ, {"FIRESTORE_EMULATOR_HOST": ""}):
            for project in ("", "unrelated", "demo-venticorn"):
                with self.assertRaises(ValueError):
                    client(project)

    def test_validate_before_use(self):
        data = b"test"
        catalog = dict(bytes=len(data), sha256=hashlib.sha256(data).hexdigest())
        for bad in (b"", None, b"fake", b"test!"):
            with self.assertRaises(ProofError):
                validate(bad, catalog)
        self.assertEqual(validate(data, catalog), data)

    def test_untrusted_index_never_fetches_blobs(self):
        db = Mock()
        snapshot = db.document.return_value.get.return_value
        library = LiveCatalog(
            db, sys.executable, Ed25519PrivateKey.generate().public_key()
        )
        snapshot.exists = False
        with self.assertRaises(ProofError):
            library.current()
        snapshot.exists = True
        for fields in ({"sha256": "f" * 64}, {"index": b"{}", "signature": b"x" * 64}):
            snapshot.to_dict.return_value = fields
            with self.assertRaises(ProofError):
                library.current()
        db.get_all.assert_not_called()


def signed(key, index):
    snapshot = Mock(exists=True)
    body = encode(index)
    snapshot.to_dict.return_value = dict(index=body, signature=key.sign(DOMAIN + body))
    return snapshot


def documents(parts):
    results = []
    for k, v in reversed(list(parts.items())):
        doc = Mock(id=k, exists=True)
        doc.get.return_value = v
        results.append(doc)
    return results


class ReaderTest(unittest.TestCase):
    def setUp(self):
        self.key = Ed25519PrivateKey.generate()
        self.db = Mock()
        self.ref = self.db.document.return_value
        self.reader = LiveCatalog(self.db, sys.executable, self.key.public_key())
        self.a = {"shared": b"fixed", "layout": b"old"}
        self.b = {"shared": b"fixed", "layout": b"new", "t089": b"added"}
        self.ref.get.return_value = self.snapshot(self.a)

    def snapshot(self, parts):
        data = b"".join(parts.values())
        return signed(
            self.key,
            dict(
                catalog=dict(
                    theorems=[],
                    bytes=len(data),
                    sha256=hashlib.sha256(data).hexdigest(),
                ),
                layout=[[k, len(v)] for k, v in parts.items()],
                parts={k: hashlib.sha256(v).hexdigest() for k, v in parts.items()},
            ),
        )

    def test_fetch_only_changes_and_preserve_open_requests(self):
        self.db.get_all.side_effect = [
            documents(self.a),
            documents({"layout": b"new", "t089": b"added"}),
        ]
        old = self.reader.current()
        self.assertIs(old, self.reader.current())
        self.ref.get.return_value = self.snapshot(self.b)
        updated = self.reader.current()
        self.assertEqual(updated.archive(), b"fixednewadded")
        self.assertEqual(old.archive(), b"fixedold")
        self.assertEqual(
            [len(c.args[0]) for c in self.db.get_all.call_args_list], [2, 2]
        )
        self.assertEqual(self.ref.get.call_count, 3)
        self.ref.get.return_value.exists = False
        with self.assertRaises(ProofError):
            self.reader.current()

    def test_changed_during_read_retries_with_new_catalog(self):
        self.ref.get.side_effect = [self.snapshot(self.a), self.snapshot(self.b)]
        self.db.get_all.side_effect = [
            documents({**self.a, "layout": b"new"}),
            documents(self.b),
        ]
        self.assertEqual(self.reader.current().archive(), b"fixednewadded")
        self.assertEqual(self.ref.get.call_count, 2)

    def test_no_partial_cache_or_stale_fallback(self):
        self.db.get_all.side_effect = [
            documents(self.a),
            [],
            documents({"layout": b"bad"}),
            documents({"layout": b"new", "t089": b"added"}),
        ]
        current = self.reader.current()
        self.ref.get.return_value = self.snapshot(self.b)
        for _ in range(2):
            with self.assertRaises(ProofError):
                self.reader.current()
        self.assertEqual(current.archive(), b"fixedold")
        self.assertEqual(self.reader.current().archive(), b"fixednewadded")


@unittest.skipUnless(
    os.getenv("VENTICORN_TEST_ZIP")
    and os.getenv("VENTICORN_TEST_CATALOG")
    and os.getenv("VENTICORN_CHECKER"),
    "needs the ZIP, catalog and checker",
)
class ArchiveTest(unittest.TestCase):
    def setUp(self):
        self.path = Path(os.environ["VENTICORN_TEST_ZIP"])
        self.checker = os.environ["VENTICORN_CHECKER"]
        self.catalog = json.loads(
            Path(os.environ["VENTICORN_TEST_CATALOG"]).read_text()
        )
        self.library = Library(self.path.read_bytes(), self.checker, self.catalog)

    def test_discarded_and_extra_certificate_are_rejected(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.library.unpack(root)
            cert = root / "src/top100/certs/theorem_011_infinitude_of_primes.jsonl"
            record = cert.read_bytes()
            for invalid in (b"", record + record):
                cert.write_bytes(invalid)
                with self.assertRaises(ProofError):
                    self.library._replay(root)

    def test_each_search_rechecks_its_module_on_a_verified_library(self):
        api = create_app(self.library).test_client()
        self.assertEqual(api.get("/v1/library.zip").data, self.path.read_bytes())
        self.assertEqual(api.post("/v1/check").json["checked"], self.catalog["checks"])
        for t in self.catalog["theorems"]:
            url = "/v1/theorems/" + str(t["number"])
            self.assertEqual(api.get(url).status_code, 200)
            r = api.post(url + "/prove")
            self.assertEqual(r.status_code, 200, t["module"])
            self.assertEqual(r.json["checked"], self.catalog["checks"])
            self.assertTrue(r.json["base_reused"])
            self.assertEqual(r.json["module_checked"], t["checks"])
            self.assertEqual(r.json["searches"], t["checks"])
            self.assertEqual(len(r.json["certificates"]), t["checks"])
            self.assertEqual(
                r.json["certificates"][-1]["goal"],
                t["module"].replace("theorem_", "top100_", 1),
            )
        self.assertEqual(self.library.archive(), self.path.read_bytes())

    def test_warm_replay_rejects_a_corrupted_replacement(self):
        from cloud import proof_library

        self.library.check()
        run = proof_library._run

        def damage_search_output(exe, root, args, expected, **kwargs):
            if args[0] == "verify":
                run(exe, root, args, expected, **kwargs)
                cert = (
                    root
                    / "src/top100/certs/theorem_069_greatest_common_divisor_algorithm.jsonl"
                )
                rows = [json.loads(row) for row in cert.read_bytes().splitlines()]
                # The GCD goal needs this derivation. Direct citations can
                # already be proved by the context and need no trace at all.
                self.assertTrue(rows[-1]["p"])
                rows[-1]["p"] = [{"c": "false"}]
                cert.write_text("".join(json.dumps(r) + "\n" for r in rows))
                (root / "src/prelude.ac").write_text("axiom bug { false }")
            else:
                self.assertEqual(
                    args[:2],
                    ["check", "top100.theorem_069_greatest_common_divisor_algorithm"],
                )
                self.assertNotIn("axiom bug", (root / "src/prelude.ac").read_text())
                run(exe, root, args, expected, **kwargs)

        with patch.object(
            proof_library, "_run", side_effect=damage_search_output
        ) as cmd:
            with self.assertRaises(ProofError):
                self.library.prove(69)
            self.assertEqual(cmd.call_count, 2)

    def test_numeric_prefix_cannot_hide_an_axiom(self):
        from cloud.publish import package

        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "example.ac").write_text("1axiom hidden { false }")
            with self.assertRaisesRegex(ProofError, "axioms"):
                describe(package(root), {})

    def test_reserved_submission_module(self):
        from cloud.publish import package

        for path in (
            "src/submission.ac",
            "src/submission/interface.ac",
            "src/certs/submission.jsonl",
        ):
            with self.subTest(path=path), TemporaryDirectory() as tmp:
                target = Path(tmp) / path
                target.parent.mkdir(parents=True)
                target.write_bytes(b"")
                with self.assertRaisesRegex(ProofError, "reserved"):
                    describe(package(Path(tmp)), {})

    def test_split_roundtrip_and_malformed_catalog(self):
        data = self.path.read_bytes()
        index, parts = split(data, self.catalog)
        self.assertEqual(assemble(index, parts), data)
        with self.assertRaises(ProofError):
            assemble({**index, "layout": index["layout"][:-1]}, parts)
        with self.assertRaises(ProofError):
            describe(data, {})
        t = self.catalog["theorems"][0]
        for targets in (
            [t, t],
            [{**t, "module": "../not_a_target"}],
            [{**t, "number": 0}],
        ):
            with self.assertRaises(ProofError):
                Library(data, self.checker, {**self.catalog, "theorems": targets})
        with self.assertRaises(ProofError), TemporaryDirectory() as tmp:
            Library(data, self.checker, {**self.catalog, "theorems": [t]}).unpack(
                Path(tmp)
            )

    @unittest.skipUnless(
        os.getenv("FIRESTORE_EMULATOR_HOST"), "requires a local emulator"
    )
    def test_live_publish(self):
        from google.api_core.exceptions import FailedPrecondition, Conflict

        db = client("demo-venticorn")
        key = Ed25519PrivateKey.generate()
        with self.assertRaises(ProofError):
            publish(db, self.checker, self.path, key)
        with self.assertRaises(ProofError):
            publish(
                db,
                self.checker,
                self.path,
                key,
                initialize={**self.catalog, "checks": 0},
            )
        first = publish(db, self.checker, self.path, key, initialize=self.catalog)
        self.assertEqual(first["checked"], self.catalog["checks"])
        self.assertEqual(publish(db, self.checker, self.path, key)["writes"], 0)
        reader = LiveCatalog(db, self.checker, key.public_key())
        original = reader.current()
        with patch.object(LiveCatalog, "from_env", return_value=reader):
            api = create_app().test_client()
            self.assertEqual(api.get("/v1/library.zip").data, self.path.read_bytes())
            self.assertEqual(
                api.post("/v1/check").json["checked"], self.catalog["checks"]
            )
            warm = api.post("/v1/theorems/69/prove").json
            self.assertEqual(warm["searches"], 8)
            self.assertFalse(warm["base_reused"])
            self.assertLess(warm["checked"], first["checked"])
            again = api.post("/v1/theorems/69/prove").json
            self.assertTrue(again["base_reused"])
            self.assertEqual(again["replayed_now"], 8)
            ref = db.document(DOCUMENT)
            stale = ref.get()
            index = json.loads(stale.get("index"))
            parts = read_parts(ref, db, index, {})
            with self.assertRaises(ProofError):
                publish(db, self.checker, self.path, Ed25519PrivateKey.generate())
            unused = set(range(1, 101)) - original.theorems.keys()
            if not unused:
                self.skipTest(
                    "The catalog has no unused theorem number for this fixture."
                )
            number = max(unused)
            example = f"theorem_{number:03d}_example"
            # A failed proof, changed prerequisite or explicit axiom must
            # leave the working catalog untouched.
            with TemporaryDirectory() as tmp:
                root = Path(tmp)
                original.unpack(root)
                target = root / f"src/top100/{example}.ac"
                target.write_text("axiom invented { false }\n")
                with self.assertRaisesRegex(ProofError, "axioms"):
                    publish(db, self.checker, root, key, {number: "Example"})
                target.write_text(f"theorem top100_{number:03d}_example {{ false }}\n")
                (root / f"src/top100/certs/{example}.jsonl").write_text(
                    json.dumps(dict(goal=f"top100_{number:03d}_example", p=[])) + "\n"
                )
                with self.assertRaises(ProofError):
                    publish(db, self.checker, root, key, {number: "Example"})
                (root / "src/nat/nat_base.ac").write_text("// changed\n")
                with self.assertRaisesRegex(ProofError, "changed or missing"):
                    publish(db, self.checker, root, key, {number: "Example"})
                self.assertEqual(ref.get().update_time, stale.update_time)
            # A running worker must notice a verified addition.
            with TemporaryDirectory() as tmp:
                import subprocess

                root = Path(tmp)
                original.unpack(root)
                (root / f"src/top100/{example}.ac").write_text(
                    f"theorem top100_{number:03d}_example[T](x: T) {{ x = x }}\n"
                )
                subprocess.run(
                    [
                        str(Path(self.checker).resolve()),
                        "verify",
                        f"top100.{example}",
                        "--lib",
                        str(root),
                        "--force-search",
                        "--save-results",
                        "--jobs",
                        "1",
                    ],
                    capture_output=True,
                    check=True,
                )
                with patch.object(
                    Library, "prove", autospec=True, side_effect=Library.prove
                ) as prove:
                    second = publish(db, self.checker, root, key, {number: "Example"})
                    prove.assert_called_once()
                    scope, requested = prove.call_args.args
                    self.assertEqual(requested, number)
                    self.assertEqual(set(scope.theorems), {number})
                self.assertEqual(second["parts_written"], ["layout", f"t{number:03d}"])
                self.assertEqual(second["writes"], 3)
                # A writer that started before the real publication cannot
                # replace the catalog or any of the newly committed bytes.
                self.assertNotEqual(ref.get().update_time, stale.update_time)
                current = LiveCatalog(db, self.checker, key.public_key()).current()
                new_index = json.loads(ref.get().get("index"))
                new_parts = read_parts(ref, db, new_index, {})
                self.assertEqual(assemble(new_index, new_parts), current.archive())
                with self.assertRaises((FailedPrecondition, Conflict)):
                    commit(db, stale, key, new_index, index, parts)
                self.assertEqual(
                    ref.collection("parts").document("layout").get().get("data"),
                    new_parts["layout"],
                )
                self.assertEqual(
                    api.get("/v1/library").json["checks"], first["checked"] + 1
                )
                cold = api.post(f"/v1/theorems/{number}/prove").json
                self.assertEqual(cold["searches"], 1)
                self.assertFalse(cold["base_reused"])
                self.assertEqual(original.archive(), self.path.read_bytes())
                with self.assertRaises(ProofError):
                    ensure_extension(reader.current().archive(), self.path.read_bytes())
                with self.assertRaises(ProofError):
                    publish(db, self.checker, self.path, key)
                self.assertEqual(publish(db, self.checker, root, key)["writes"], 0)
            ref.update({"signature": b"broken"})
            self.assertEqual(api.get("/v1/library").status_code, 422)


if __name__ == "__main__":
    unittest.main()
