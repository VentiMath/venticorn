from pathlib import Path
import sys
import io
import lzma
from tempfile import TemporaryDirectory
from zipfile import ZipFile, ZipInfo
from unittest import TestCase
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cloud.extended import Extended, digest, get_data, inventory, unpack
from cloud.proof_library import ProofError
from cloud.server import create_app


class TestExtra(TestCase):
    def setUp(self):
        self.tmp = TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.src = self.root / "src/top100"
        (self.src / "certs").mkdir(parents=True)
        (self.root / "LICENSE").write_bytes(b"License")
        (self.root / "acorn.toml").write_bytes(b"project_format_version = 27\n")
        (self.src / "theorem_002_example.ac").write_text(
            "theorem top100_002_example { true }"
        )
        (self.src / "certs/theorem_002_example.jsonl").write_text(
            '{"goal":"top100_002_example","p":[]}\n'
        )
        self.refs = {
            "2": ["Example", "top100.theorem_002_example", ["top100_002_example"]]
        }
        self.spec = inventory(self.root, self.refs)
        self.data = self.pack()
        self.extra = Extended(self.spec, sys.executable, Mock(return_value=self.data))
        self.lib = Mock(extended=self.extra, theorems={1: None})
        self.lib.catalog.return_value = {"theorems": [1]}
        self.api = create_app(self.lib).test_client()

    def pack(self, unsafe=False):
        stream = io.BytesIO()
        files = [p for p in self.root.rglob("*") if p.is_file()]
        with ZipFile(stream, "w") as archive:
            for p in files:
                item = ZipInfo(p.relative_to(self.root).as_posix())
                item.external_attr = 0o100644 << 16
                archive.writestr(item, p.read_bytes())
            if unsafe:
                item = ZipInfo("../bad")
                item.external_attr = 0o100644 << 16
                archive.writestr(item, b"bad")
        blob = lzma.compress(stream.getvalue(), preset=3)
        self.spec.update(
            sha256=digest(blob),
            bytes=len(blob),
            project_sha256=digest(stream.getvalue()),
            pages=[digest(blob)],
            expanded_bytes=sum(p.stat().st_size for p in files),
        )
        return blob

    def test_listing_and_basic_submit_are_lazy(self):
        info = self.api.get("/v1/library").json
        self.assertEqual(info["extended"]["cache"], "not_loaded")
        self.assertEqual(info["topic_count"], 2)
        self.lib.theorem.return_value = {"number": 1}
        self.assertEqual(self.api.get("/v1/theorems/1").json, {"number": 1})
        self.assertEqual(
            self.api.post("/v1/extended/theorems/2/check", data=b"x").status_code, 400
        )
        self.assertEqual(
            self.api.post("/v1/extended/theorems/72/check").status_code, 404
        )
        self.extra.load.assert_not_called()
        self.assertFalse(self.api.get("/v1/theorems/2").json["prerequisites_checked"])
        self.assertEqual(self.extra.status(), "loaded")

    @patch("cloud.extended._run")
    def test_head_reads_details_without_starting_replay(self, run):
        response = self.api.head("/v1/extended/theorems/2")
        self.assertEqual(response.status_code, 200)
        self.assertEqual(response.data, b"")
        run.assert_not_called()
        self.assertEqual(self.extra.status(), "loaded")

    @patch("cloud.extended._run")
    def test_full_then_warm_and_fail_closed(self, run):
        r = self.api.post("/v1/extended/theorems/2/check")
        self.assertFalse(r.json["base_reused"])
        self.assertEqual(run.call_count, 1)
        self.assertIn("--strict", run.call_args.args[2])
        self.assertNotIn("top100.theorem_002_example", run.call_args.args[2])
        self.assertTrue(
            self.api.post("/v1/extended/theorems/2/check").json["base_reused"]
        )
        self.assertIn("top100.theorem_002_example", run.call_args.args[2])
        run.side_effect = ProofError("hidden")
        self.assertEqual(self.api.post("/v1/extended/check").status_code, 422)
        self.assertFalse(self.extra.verified)
        self.assertEqual(
            self.api.post("/v1/extended/theorems/2/check").status_code, 422
        )
        self.assertNotIn("top100.theorem_002_example", run.call_args.args[2])
        self.extra.load.assert_called_once()

    def test_bad_archive(self):
        self.extra.load.return_value = b"bad"
        self.assertEqual(self.api.get("/v1/extended/library.zip.xz").status_code, 422)
        self.assertIsNone(self.extra.data)
        with self.assertRaises(ProofError), TemporaryDirectory() as tmp:
            unpack(Path(tmp), self.pack(True), self.spec)

    def test_corrupt_page(self):
        ref, db = Mock(), Mock()
        ref.collection.return_value.document.return_value.id = "data00"
        d = Mock(id="data00", exists=True)
        db.get_all.return_value = [d]
        d.get.return_value = self.data
        self.assertEqual(get_data(db, ref, self.spec), self.data)
        d.get.return_value = self.data[:-1] + b"*"
        with self.assertRaises(ProofError):
            get_data(db, ref, self.spec)
        db.get_all.return_value = []
        with self.assertRaises(ProofError):
            get_data(db, ref, self.spec)

    def test_read_scoped_pages_and_reuse_only_verified_bytes(self):
        ref, db = Mock(), Mock()
        ref.collection.return_value.document.side_effect = lambda k: Mock(id=k)
        pages = {"data00": b"shared", "data01": b"limited", "data02": b"full"}
        reads = []

        def fetch(refs, **kwargs):
            for doc in reversed(refs):
                reads.append(doc.id)
                record = Mock(id=doc.id, exists=True)
                record.get.return_value = pages[doc.id]
                yield record

        def spec(index, tail):
            data = b"shared" + tail
            return dict(
                self.spec,
                split=6,
                bytes=len(data),
                sha256=digest(data),
                pages=[digest(b"shared"), digest(tail)],
                blocks=[0, index],
            )

        db.get_all.side_effect = fetch
        full, scoped = spec(2, b"full"), spec(1, b"limited")
        full["scopes"] = {"2": scoped}
        project = Extended.from_catalog(db, ref, full, sys.executable)
        self.lib.extended = project
        pages["data01"] = b"damaged"
        self.assertEqual(
            self.api.get("/v1/extended/theorems/2/library.zip.xz").status_code, 422
        )
        reads.clear()
        pages["data01"] = b"limited"
        self.assertEqual(
            self.api.get("/v1/extended/theorems/2/library.zip.xz").data,
            b"sharedlimited",
        )
        self.assertEqual(sorted(reads), ["data00", "data01"])
        info = self.api.get("/v1/library").json["extended"]
        self.assertEqual(
            (info["cache"], info["scope_cache"]), ("not_loaded", {"2": "loaded"})
        )
        self.assertEqual(
            self.api.get("/v1/extended/library.zip.xz").data, b"sharedfull"
        )
        self.assertEqual(sorted(reads), sorted(pages))
        self.assertFalse(project.verified)
        self.assertFalse(project.select(2).verified)

    @patch("cloud.extended._run")
    def test_scoped_replay_is_independent_and_statement_bound(self, run):
        raw = lzma.decompress(self.data)
        left, right = lzma.compress(raw[:50]), lzma.compress(raw[50:])
        view = dict(
            self.spec,
            split=len(left),
            bytes=len(left + right),
            sha256=digest(left + right),
        )
        main = dict(self.spec, scopes={"2": view})
        with patch("cloud.extended.get_data", return_value=left + right) as load:
            project = Extended.from_catalog(None, None, main, sys.executable)
            self.lib.extended = project
            self.assertEqual(
                self.api.post("/v1/extended/theorems/2/check").json["checked"], 1
            )
            self.assertTrue(project.select(2).verified)
            self.assertEqual(project.status(), "not_loaded")
            self.assertEqual(load.call_count, 1)
            self.assertIs(load.call_args.args[2], view)
        view["theorems"] = [{**view["theorems"][0], "goals": ["other"]}]
        with self.assertRaises(ProofError):
            Extended.from_catalog(None, None, main, sys.executable)

    def test_axiom_or_missing_proof(self):
        f = self.src / "theorem_002_example.ac"
        for text in ("axiom top100_002_example { true }", "theorem change { true }"):
            f.write_text(text)
            with self.assertRaises(ProofError):
                inventory(self.root, self.refs)
        f.write_text("theorem top100_002_example { true }")
        self.spec["checks"] = 2
        with self.assertRaises(ProofError), TemporaryDirectory() as tmp:
            unpack(Path(tmp), self.data, self.spec)

    @patch("cloud.extended._run")
    def test_package_target_counts_all_certificates(self, run):
        package = self.root / "src" / "sample"
        (package / "certs").mkdir(parents=True)
        (package / "interface.ac").write_text("// public interface")
        (package / "certs" / "left.jsonl").write_bytes(b"{}\n{}\n")
        (package / "certs" / "right.jsonl").write_bytes(b"{}\n")
        self.assertEqual(
            self.extra.replay(self.root, {"module": "sample.left", "checks": 2}), 3
        )
        expected = run.call_args.args[3]
        self.assertIn("rebuilt modules: 2", expected)
        self.assertIn("3/3 OK", expected)
        self.assertIn("0 searches performed", expected)
