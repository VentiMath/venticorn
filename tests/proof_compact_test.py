"""Exercise a real signed layout through the same entry points as the service."""

from hashlib import sha256
import io
import json
import os
from pathlib import Path
import subprocess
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

    def test_large_catalog_keeps_small_selections_small(self):
        # Cross the old 16 MiB ceiling with individually compressible modules.
        # Only the first target depends on these files.
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            with ZipFile(io.BytesIO(self.data)) as archive:
                archive.extractall(root)
            block = b"".join(f"// source line {i:06d}\n".encode() for i in range(5000))
            for name in ("shared", "only_in_certificate"):
                (root / "src" / (name + ".ac")).write_bytes(block * 81)
            data = package(root)
            catalog = describe(data, {1: "First", 2: "Second"})
        plan = {**self.plan, "top100.theorem_002_second": []}
        self.serve(data, catalog, plan, {})
        self.assertEqual(self.api.get("/v1/theorems/2").status_code, 200)
        small = self.reader.current(number=2)
        self.assertNotIn("t001", self.reads)
        self.assertLess(len(small.archive()), 4096)
        for lib in (self.reader.current(number=1), self.reader.current()):
            with TemporaryDirectory() as tmp:
                root = Path(tmp)
                lib.unpack(root)
                size = sum(f.stat().st_size for f in root.rglob("*.ac"))
                self.assertGreater(size, 16 * 1024 * 1024)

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
        os.getenv("VENTICORN_CHECKER") and os.getenv("VENTICORN_REPLAY"),
        "needs checker and replay helper",
    )
    def test_named_proofs_share_prerequisites_and_recheck_targets(self):
        self.checker = str(Path(os.environ["VENTICORN_CHECKER"]).resolve())
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / "src"
            (src / "top100").mkdir(parents=True)
            (root / "LICENSE").touch()
            (root / "acorn.toml").write_text("project_format_version = 27\n")
            (src / "prelude.ac").touch()
            (src / "shared.ac").write_text(
                "theorem same(p: Bool) { p = p }\n"
                "theorem excluded(p: Bool) { p or not p }\n"
            )
            (src / "extra.ac").write_text(
                "from shared import excluded\n"
                "theorem reverse(p: Bool) { not p or p } by { excluded(p) }\n"
            )
            (src / "top100/theorem_001_first.ac").write_text(
                "from shared import same\n"
                "theorem top100_001_first(p: Bool) { p = p } by { same(p) }\n"
            )
            (src / "top100/theorem_002_second.ac").write_text(
                "from extra import reverse\n"
                "theorem top100_002_second(p: Bool) { p or not p } by { reverse(p) }\n"
            )
            subprocess.run(
                [
                    self.checker,
                    "verify",
                    "--jobs",
                    "1",
                    "--force-search",
                    "--save-results",
                ],
                cwd=root,
                check=True,
                stdout=subprocess.PIPE,
                timeout=30,
            )
            edges = {}
            plan = build_plan(root, self.checker, source_edges=edges)
            data = package(root)
            extra = src / "certs/extra.jsonl"
            row = json.loads(extra.read_bytes())
            row["p"] = [{"c": "false"}]
            extra.write_text(json.dumps(row) + "\n")
            corrupt = package(root)
        catalog = describe(data, {1: "First", 2: "Second"})
        self.serve(data, catalog, plan, edges)

        # Only the two shared.ac obligations overlap. The second proof still
        # needs extra.ac, its saved target, and a freshly generated target.
        for number, checked, shared, repeat in (
            (1, 3, 0, False),
            (2, 4, 2, False),
            (2, 4, 0, True),
        ):
            with self.subTest(number=number, repeat=repeat):
                r = self.api.post(f"/v1/theorems/{number}/prove")
                self.assertEqual(r.status_code, 200, r.json)
                result = r.json
                self.assertEqual(result["base_sha256"], catalog["sha256"])
                self.assertIs(result["base_reused"], repeat)
                self.assertIs(type(result.get("shared_checks")), int)
                self.assertEqual(result["shared_checks"], shared)
                self.assertEqual(result["checked"], checked)
                self.assertEqual(result["catalog_checks"], 5)
                self.assertEqual(result["module_checked"], 1)
                self.assertEqual(result["searches"], 1)
                self.assertEqual(len(result["certificates"]), 1)
                self.assertEqual(
                    result["replayed_now"], 1 + (0 if repeat else checked - shared)
                )
                if number == 1:
                    self.assertNotIn("t002", self.reads)

        # Import-only submissions and explicit audits still check their bases.
        r = self.api.post(
            "/v1/prove",
            data="from shared import same\ntheorem submitted(p: Bool) { p = p }",
            content_type="text/plain",
        )
        self.assertEqual(r.status_code, 200, r.json)
        self.assertIs(r.json["base_reused"], False)
        self.assertEqual(r.json["replayed_now"], 3)
        r = self.api.post("/v1/check")
        self.assertEqual(r.status_code, 200, r.json)
        self.assertEqual(r.json["checked"], 5)
        self.assertEqual(r.json["searches"], 0)

        # A valid signature and a checked common prefix cannot authorize a
        # broken new dependency. A failed attempt must not mark it verified.
        self.serve(corrupt, describe(corrupt, {1: "First", 2: "Second"}), plan, edges)
        r = self.api.post("/v1/theorems/1/prove")
        self.assertEqual(r.status_code, 200, r.json)
        self.assertFalse(r.json["base_reused"])
        for _ in range(2):
            r = self.api.post("/v1/theorems/2/prove")
            self.assertEqual(r.status_code, 422, r.json)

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
