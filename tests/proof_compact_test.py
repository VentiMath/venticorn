"""Exercise a real signed layout through the same entry points as the service."""

from hashlib import sha256
import io
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless
from unittest.mock import Mock, patch
from zipfile import ZipFile

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cloud.catalog import DOMAIN, LiveCatalog, encode, split
from cloud.dependency_plan import build_plan, closure, files_for
from cloud.proof_library import Library
from cloud.publish import describe, package
from cloud.server import create_app


class CompactTests(TestCase):
    def serve(self, data, catalog, plan, imports):
        index, parts = split(data, catalog, plan=plan)
        index["imports"] = imports
        payload = encode(index)
        key = Ed25519PrivateKey.generate()
        db = Mock()
        reader = LiveCatalog(db, sys.executable, key.public_key())
        reader.checker = getattr(self, "checker", sys.executable)
        snapshot = db.document.return_value.get.return_value
        snapshot.exists = True
        snapshot.to_dict.return_value = dict(
            index=payload, signature=key.sign(DOMAIN + payload)
        )
        db.document.return_value.collection.return_value.document.side_effect = (
            lambda k: k
        )
        self.reads = []

        def fetch(keys, **kwargs):
            docs = []
            self.reads.extend(keys)
            for k in reversed(keys):
                doc = Mock(id=k, exists=True)
                doc.get.return_value = parts[k]
                docs.append(doc)
            return docs

        db.get_all.side_effect = fetch
        loader = patch.object(LiveCatalog, "from_env", return_value=reader)
        loader.start()
        self.addCleanup(loader.stop)
        self.api = create_app().test_client()
        self.reader = reader
        self.parts = parts

    def setUp(self):
        plan = {
            "prelude": [],
            "shared": [],
            "only_in_certificate": [],
            "top100.theorem_001_first": ["only_in_certificate", "shared"],
            "top100.theorem_002_second": ["shared"],
        }
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for f in files_for(plan, plan):
                p = root / f
                p.parent.mkdir(parents=True, exist_ok=True)
                p.touch()
            (root / "acorn.toml").write_text("project_format_version = 27\n")
            (root / "src/certs/manifest.json").write_text(
                '{"dependencies":{},"implementation":{}}'
            )
            for name in ("001_first", "002_second"):
                (root / f"src/top100/theorem_{name}.ac").write_text(
                    f"theorem top100_{name} {{ true }}"
                )
                (root / f"src/top100/certs/theorem_{name}.jsonl").write_text(
                    json.dumps({"goal": f"top100_{name}", "p": []}) + "\n"
                )
            self.data = package(root)
        catalog = describe(self.data, {1: "First", 2: "Second"})
        self.plan = plan
        self.serve(self.data, catalog, plan, {})

    def test_listing_and_detail_do_not_download_proofs_of_other_theorems(self):
        self.assertEqual(self.api.get("/v1/library").json["checks"], 2)
        self.assertEqual(self.api.post("/v1/theorems/3/prove").status_code, 404)
        self.assertEqual(self.reads, [])
        detail = self.api.get("/v1/theorems/1").json
        self.assertEqual(detail["source"], "theorem top100_001_first { true }")
        self.assertEqual(self.reads, ["layout", "t001"])
        self.assertEqual(detail["sha256"], sha256(self.data).hexdigest())

    def test_projection_excludes_other_files_and_preserves_full_export(self):
        lib = self.reader.current(number=1)
        expected = files_for(
            closure(self.plan, ["top100.theorem_001_first"]), self.plan
        )
        with ZipFile(io.BytesIO(lib.archive())) as z:
            self.assertEqual(set(z.namelist()), expected)
        self.assertNotIn("t002", self.reads)
        self.assertEqual(lib.catalog()["checks"], 1)
        self.assertEqual(lib.catalog_checks, 2)
        self.assertIs(self.reader.current(imports={"top100.theorem_001_first"}), lib)
        self.assertEqual(self.api.get("/v1/library.zip").data, self.data)
        self.assertCountEqual(self.reads, self.parts)

    def test_imports_restrict_even_a_shared_document_to_selected_files(self):
        lib = self.reader.current(imports={"shared"})
        with ZipFile(io.BytesIO(lib.archive())) as z:
            self.assertEqual(
                set(z.namelist()), files_for({"prelude", "shared"}, self.plan)
            )
        self.assertFalse(any(k.startswith("t") for k in self.reads))
        self.assertEqual(
            self.api.post(
                "/v1/review",
                data="import unknown\ntheorem ok { true }",
                content_type="text/plain",
            ).status_code,
            400,
        )

    @skipUnless(
        all(
            os.getenv(k)
            for k in (
                "VENTICORN_TEST_ZIP",
                "VENTICORN_TEST_CATALOG",
                "VENTICORN_CHECKER",
            )
        ),
        "needs signed compact project and checker",
    )
    def test_package_imports_and_fresh_proofs(self):
        self.checker = os.environ["VENTICORN_CHECKER"]
        data = Path(os.environ["VENTICORN_TEST_ZIP"]).read_bytes()
        meta = json.loads(Path(os.environ["VENTICORN_TEST_CATALOG"]).read_bytes())
        edges = {}
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            Library(data, self.checker, meta).unpack(root)
            plan = build_plan(root, self.checker, source_edges=edges)
        self.serve(data, meta, plan, edges)
        for src in (
            "theorem same(p: Bool) { p = p }",
            "from nat import Nat\ntheorem swap(a: Nat,b: Nat) { a+b=b+a }",
        ):
            r = self.api.post("/v1/prove", data=src, content_type="text/plain")
            self.assertEqual(r.status_code, 200, r.json)
            self.assertLess(r.json["checked"], meta["checks"])
            self.assertEqual(r.json["checked"], r.json["replayed_now"])
            self.assertEqual(r.json["catalog_checks"], meta["checks"])
        self.assertFalse(any(k.startswith("t") for k in self.reads))
        for reused in (False, True):
            r = self.api.post("/v1/theorems/69/prove")
            self.assertEqual(r.status_code, 200, r.json)
            self.assertEqual(r.json["base_reused"], reused)
            self.assertEqual(r.json["base_sha256"], meta["sha256"])
            self.assertLess(r.json["checked"], meta["checks"])
            self.assertEqual(
                r.json["replayed_now"],
                r.json["module_checked"] + (0 if reused else r.json["checked"]),
            )
