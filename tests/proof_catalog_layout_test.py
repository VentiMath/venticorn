"""Local checks of signed catalog grouping, selective reads and revision changes."""

from hashlib import sha256
import io
from pathlib import Path
import sys
from types import SimpleNamespace
from unittest import TestCase
from unittest.mock import Mock, patch
from zipfile import ZipFile

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cloud.catalog import (
    DOMAIN,
    PART_LIMIT,
    LiveCatalog,
    assemble,
    encode,
    read_parts,
    split,
)
from cloud.dependency_plan import INTERFACE, files_for
from cloud.proof_library import ProofError


def docs(parts):
    result = []
    for name, data in reversed(list(parts.items())):
        doc = Mock(id=name, exists=True)
        doc.get.return_value = data
        result.append(doc)
    return result


class TestLayout(TestCase):
    def project(self, extra=False, large=False):
        plan = {
            "prelude": [],
            "unused": [],
            "natural": [INTERFACE, "natural.base"],
            "natural.base": ["natural"],
            "support": ["natural"],
            "top100.theorem_001_first": ["support"],
            "top100.theorem_002_second": [],
        }
        if extra:
            plan["top100.theorem_003_third"] = ["support"]
        data = io.BytesIO()
        with ZipFile(data, "w") as archive:
            for path in sorted(files_for(plan, plan)):
                archive.writestr(
                    path,
                    b"a" * PART_LIMIT
                    if large and path == "src/natural/base.ac"
                    else path.encode(),
                )
        raw = data.getvalue()
        catalog = dict(
            bytes=len(raw),
            sha256=sha256(raw).hexdigest(),
            theorems=[
                dict(number=int(name.split("_")[1]), module=name.split(".")[1])
                for name in plan
                if name.startswith("top100.")
            ],
        )
        return raw, split(raw, catalog, plan=plan)

    def test_identical_consumers_stay_together(self):
        raw, (index, blobs) = self.project()
        self.assertEqual(assemble(index, blobs), raw)
        self.assertEqual(len(blobs), 6)
        group = next(
            k for k, v in blobs.items() if b"src/support.ac" in v and k.startswith("g")
        )
        self.assertRegex(group, r"^g[0-9a-f]{20}$")
        for path in (
            "src/natural/base.ac",
            "src/natural/certs/base.jsonl",
            "src/natural/interface.ac",
            "src/natural/certs/manifest.json",
        ):
            self.assertIn(path.encode(), blobs[group])
        self.assertNotIn(b"src/prelude.ac", blobs[group])
        self.assertNotIn(b"src/unused.ac", blobs[group])
        self.assertIn(b"src/top100/theorem_001_first.ac", blobs["t001"])
        self.assertIn(b"src/top100/certs/theorem_001_first.jsonl", blobs["t001"])
        self.assertTrue(blobs["layout"].startswith(b"PK\x03\x04"))
        self.assertIn(b"PK\x05\x06", blobs["layout"])
        for path in ("LICENSE", "acorn.toml", "src/certs/manifest.json"):
            self.assertGreaterEqual(blobs["layout"].count(path.encode()), 2)
        _, (_, more) = self.project(extra=True)
        self.assertEqual(blobs[group], more[group])

    def test_paging_preserves_original_records(self):
        raw, (index, blobs) = self.project(large=True)
        group = next(k[:-2] for k in blobs if k.endswith("_1"))
        self.assertEqual(len(blobs[group]), PART_LIMIT)
        self.assertEqual(assemble(index, blobs), raw)
        db = Mock()
        db.get_all.return_value = docs(blobs)
        self.assertEqual(read_parts(Mock(), db, index, {}), blobs)

    def test_selected_reads_validate_the_whole_directory_and_reject_extra_data(self):
        db = Mock()
        ref = Mock()
        index = {
            "plan": {},
            "parts": {
                f"g{i:020x}": sha256(str(i).encode()).hexdigest() for i in range(160)
            },
        }
        key = next(iter(index["parts"]))
        cached = {index["parts"][key]: b"0"}
        self.assertEqual(
            read_parts(ref, db, index, cached, selected={key}), {key: b"0"}
        )
        self.assertEqual(read_parts(ref, db, index, cached, selected=set()), {})
        with self.assertRaises(ProofError):
            read_parts(ref, db, index, cached, selected={"missing"})
        for bad in ("g", "shared", "g" + "f" * 20 + "_0", "../layout"):
            invalid = dict(
                index, parts={**index["parts"], bad: sha256(b"a").hexdigest()}
            )
            with self.assertRaises(ProofError):
                read_parts(ref, db, invalid, cached, selected={key})
        db.get_all.assert_not_called()
        for result in ([], docs({key: b"bad"}), docs({key: b"0", f"g{1:020x}": b"1"})):
            db.get_all.return_value = result
            with self.assertRaises(ProofError):
                read_parts(ref, db, index, {}, selected={key})


class TestPlannedReader(TestCase):
    def setUp(self):
        self.key = Ed25519PrivateKey.generate()
        self.db = Mock()
        self.ref = self.db.document.return_value
        self.reader = LiveCatalog(self.db, sys.executable, self.key.public_key())

        class Selection:
            def __init__(self, index, checker, fetch, *, shared=None):
                self.fetch = fetch
                self.shared = shared

            def select(self, *, number, imports, metadata):
                if metadata:
                    return self
                return self.fetch({f"t{number:03d}"} if number else imports)

        compact = patch.dict(
            sys.modules, {"cloud.compact": SimpleNamespace(Compact=Selection)}
        )
        compact.start()
        self.addCleanup(compact.stop)

    def snapshot(self, version, parts):
        index = dict(
            plan={}, parts={k: sha256(v).hexdigest() for k, v in parts.items()}
        )
        payload = encode(index)
        snapshot = Mock(exists=True, update_time=version)
        snapshot.to_dict.return_value = dict(
            index=payload, signature=self.key.sign(DOMAIN + payload)
        )
        return snapshot

    def test_lazy_selection_reuses_only_current_hashes(self):
        self.ref.get.return_value = self.snapshot(
            1, {"layout": b"old", "t001": b"same"}
        )
        one = self.reader.current(metadata=True)
        self.assertIs(one, self.reader.current(metadata=True))
        self.assertIsNone(one.extended)
        self.db.get_all.assert_not_called()
        self.db.get_all.side_effect = [
            docs({"layout": b"old"}),
            docs({"t001": b"same"}),
            docs({"layout": b"new"}),
        ]
        self.assertEqual(self.reader.current(imports={"layout"}), {"layout": b"old"})
        self.assertEqual(self.reader.current(number=1), {"t001": b"same"})
        self.ref.get.return_value = self.snapshot(
            2, {"layout": b"new", "t001": b"same"}
        )
        self.assertEqual(self.reader.current(), {"layout": b"new", "t001": b"same"})
        if one.shared is not None:
            self.assertIsNot(self.reader.current(metadata=True).shared, one.shared)
        self.assertNotIn(sha256(b"old").hexdigest(), self.reader._cache)
        self.assertEqual(one.fetch({"layout"}), {"layout": b"old"})
        self.assertEqual(
            [len(c.args[0]) for c in self.db.get_all.call_args_list], [1, 1, 1]
        )

    def test_retry_changed_index_on_late_fetch(self):
        old = self.snapshot(1, {"t001": b"old"})
        new = self.snapshot(2, {"t001": b"new"})
        self.ref.get.side_effect = [old, old, new]
        self.reader.current(metadata=True)
        self.db.get_all.side_effect = [docs({"t001": b"new"}), docs({"t001": b"new"})]
        self.assertEqual(self.reader.current(number=1), {"t001": b"new"})
        self.assertEqual(self.ref.get.call_count, 3)
