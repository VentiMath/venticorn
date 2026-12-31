"""Offline tests. Set VENTICORN_TEST_ZIP and VENTICORN_CHECKER for release checks."""

import hashlib
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from cloud.proof_library import Library, PIN, ProofError, client, validate, _unpack
from cloud.server import create_app


class LibraryTest(unittest.TestCase):
    def test_configuration_fails_closed(self):
        with patch.dict(os.environ, {"FIRESTORE_EMULATOR_HOST": "other:8080"}):
            for project in ("ventimath", "demo-venticorn"):
                with self.assertRaises(ValueError):
                    client(project)
        with patch.dict(os.environ, {"FIRESTORE_EMULATOR_HOST": ""}):
            for project in ("", "unrelated", "demo-venticorn"):
                with self.assertRaises(ValueError):
                    client(project)

    def test_validate_before_using_bytes_and_cache_only_on_success(self):
        data = b"test"
        with patch.dict(PIN, bytes=len(data), sha256=hashlib.sha256(data).hexdigest()):
            for bad in (b"", None, b"fake", b"test!"):
                with self.assertRaises(ProofError):
                    validate(bad)
            load = Mock(side_effect=[b"fake", data])
            lib = Library(load, sys.executable)
            with self.assertRaises(ProofError):
                lib.check()
            self.assertEqual(lib.archive(), data)
            self.assertEqual(lib.archive(), data)
            self.assertEqual(load.call_count, 2)

    def test_early_rejection_does_not_fetch(self):
        loader = Mock()
        lib = Library(loader, sys.executable)
        with self.assertRaises(KeyError):
            lib.prove(999)
        loader.assert_not_called()

    def test_missing_document_and_untrusted_metadata(self):
        db = Mock()
        snap = db.collection.return_value.document.return_value.get.return_value
        snap.exists = False
        library = Library.from_client(db, sys.executable)
        with self.assertRaises(ProofError):
            library.archive()
        snap.exists = True
        snap.to_dict.return_value = {"bundle": b"changed", "sha256": Library.digest}
        with self.assertRaises(ProofError):
            library.archive()


@unittest.skipUnless(
    os.getenv("VENTICORN_TEST_ZIP") and os.getenv("VENTICORN_CHECKER"),
    "needs the pinned ZIP and checker",
)
class ArchiveTest(unittest.TestCase):
    def setUp(self):
        self.path = Path(os.environ["VENTICORN_TEST_ZIP"])
        self.checker = os.environ["VENTICORN_CHECKER"]
        self.library = Library(self.path.read_bytes, self.checker)

    def test_discarded_and_extra_certificate_are_rejected(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            _unpack(self.library.archive(), root)
            cert = root / "src/top100/certs/theorem_011_infinitude_of_primes.jsonl"
            record = cert.read_bytes()
            for invalid in (b"", record + record):
                cert.write_bytes(invalid)
                with self.assertRaises(ProofError):
                    self.library._replay(root)

    def test_six_searches_and_full_replay(self):
        api = create_app(self.library).test_client()
        self.assertEqual(api.get("/v1/library.zip").data, self.path.read_bytes())
        self.assertEqual(api.post("/v1/check").json["checked"], PIN["checks"])
        for t in PIN["theorems"]:
            url = "/v1/theorems/" + str(t["number"])
            self.assertEqual(api.get(url).status_code, 200)
            r = api.post(url + "/prove")
            self.assertEqual(r.status_code, 200, t["module"])
            self.assertEqual(r.json["checked"], PIN["checks"])
            self.assertEqual(r.json["searches"], t["checks"])
            self.assertEqual(len(r.json["certificates"]), t["checks"])
            self.assertEqual(
                r.json["certificates"][-1]["goal"],
                t["module"].replace("theorem_", "top100_"),
            )
        self.assertEqual(self.library.archive(), self.path.read_bytes())

    @unittest.skipUnless(
        os.getenv("FIRESTORE_EMULATOR_HOST"), "requires the local emulator"
    )
    def test_create_retry_and_read_back(self):
        from cloud.publish import publish

        db = client("demo-venticorn")
        first = publish(db, self.checker, self.path)
        self.assertFalse(publish(db, self.checker, self.path)["created"])
        self.assertEqual(first["checked"], PIN["checks"])
        api = create_app(Library.from_client(db, self.checker)).test_client()
        self.assertEqual(api.get("/v1/library.zip").data, self.path.read_bytes())
        self.assertEqual(api.post("/v1/check").json["checked"], PIN["checks"])
        self.assertEqual(api.post("/v1/theorems/69/prove").json["searches"], 8)


if __name__ == "__main__":
    unittest.main()
