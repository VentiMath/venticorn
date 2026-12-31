"""Publisher-only tests for shared foundations and step removal."""

import io
import json
import os
from pathlib import Path
import sys
import unittest
from unittest.mock import Mock
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cloud.foundation_catalog import from_export, resolve_foundations
from cloud.proof_library import ProofError, client
from cloud.publish import ensure_extension, publish, commit
from cloud.catalog import DOCUMENT, LiveCatalog
from cloud.shortening import removed_steps

ENTRIES = json.loads(
    (Path(__file__).resolve().parents[1] / "cloud/foundations.json").read_text()
)


def fixture():
    buf = io.BytesIO()
    with ZipFile(buf, "w") as archive:
        archive.writestr(
            "src/example.ac",
            """// theorem bogus { false }
inductive Nat {
    zero
    suc(Nat)
}
typeclass S: Identity {
    unit(a: S) { a = a }
}
typeclass T: Other {
    property(a: T) { a = a }
}
theorem ok { true }
theorem no_certificate { true }
""",
        )
        archive.writestr("src/certs/example.jsonl", '{"goal":"ok","p":[]}\n')
    return buf.getvalue()


class FoundationTests(unittest.TestCase):
    def test_checks_symbols_and_distinguishes_proofs_from_assumptions(self):
        source = fixture()
        item = dict(
            ENTRIES[0],
            relatedTopics=[4],
            symbols=[
                "example.ac:ok",
                "example.ac:Nat.induction",
                "example.ac:Identity.unit",
            ],
        )

        def resolve(row):
            return resolve_foundations(source, {4}, [row])[row["slug"]]

        signed = {item["slug"]: resolve(item)}
        self.assertEqual(resolve_foundations(source, {4}, from_export(signed)), signed)
        refs = resolve(item)["references"]
        self.assertEqual(
            [r["kind"] for r in refs], ["theorem", "induction", "assumption"]
        )
        self.assertEqual(refs[0]["goalIndex"], 0)
        self.assertNotIn("goalIndex", refs[1])
        for symbol in [
            "../example.ac:ok",
            "example.ac:bogus",
            "example.ac:no_certificate",
            "example.ac:Identity.property",
            "example.ac:Other.induction",
            "example.ac:ok",
        ]:
            with self.subTest(symbol=symbol), self.assertRaises(ProofError):
                resolve(dict(item, symbols=["example.ac:ok", symbol]))
        for update in [
            dict(relatedTopics=[4, 4]),
            dict(relatedTopics=[23]),
            dict(slug="../unsafe"),
            dict(symbols=["example.ac:Nat.induction"]),
        ]:
            with self.assertRaises(ProofError):
                resolve(dict(item, **update))
        with self.assertRaises(ProofError):
            resolve_foundations(source, {4}, [item, item])

    def test_cannot_change_existing_entry_or_exceed_index_limit(self):
        db = Mock()
        key = Ed25519PrivateKey.generate()
        old = {"parts": {}, "catalog": {"foundations": {"first": {"name": "old"}}}}
        for change in [
            {},
            {"first": {"name": "new"}},
            {"first": {"name": "old"}, "large": "x" * 1000000},
        ]:
            with self.assertRaises(ProofError):
                commit(
                    db,
                    Mock(),
                    key,
                    old,
                    {"parts": {}, "catalog": {"foundations": change}},
                    {},
                )
        db.batch.return_value.commit.assert_not_called()

    def test_only_deletions_and_exact_renumbering(self):
        def record(steps, goal="ok"):
            return json.dumps({"goal": goal, "p": steps}).encode() + b"\n"

        a, b, c = {"c": "a"}, {"c": "b"}, {"c": "c"}
        before = record([a, b, b, dict(c, f=[2])])
        after = record([b, dict(c, f=[0])])
        self.assertEqual(removed_steps(before, after), 2)
        self.assertEqual(removed_steps(before, before), 0)
        for invalid in [dict(c, i=True), dict(c, i=1.0)]:
            with self.assertRaises(ProofError):
                removed_steps(record([a, dict(c, i=1)]), record([invalid]))
            with self.assertRaises(ProofError):
                removed_steps(record([dict(c, i=1)]), record([invalid]))
        with self.assertRaises(ProofError):
            removed_steps(record([a, dict(c, f=[])]), record([dict(c, f={})]))
        for bad in [
            b"",
            before + after,
            record([a], "replacement"),
            record([a, b, c]),
            record([b, a]),
            record([a, dict(c, f=[0])]),
            record([a, b, dict(c, f=[0])]),
            record([b, dict(c, f=[1])]),
            record([a, b, b, dict(c, f=[1])]),
            record([dict(c, f=[-1])]),
            b"not-json",
        ]:
            with self.subTest(data=bad), self.assertRaises(ProofError):
                removed_steps(before, bad)
        self.assertRaises(
            ProofError,
            removed_steps,
            record([a, b, dict(c, f=[0, 1])]),
            record([a, dict(c, f=[0, 0])]),
        )

    def test_shortening_requires_opt_in_and_preserves_sources(self):
        def data(source, proof):
            buf = io.BytesIO()
            with ZipFile(buf, "w") as archive:
                archive.writestr("src/foo.ac", source)
                archive.writestr(
                    "src/certs/foo.jsonl", json.dumps(dict(goal="foo", p=proof))
                )
            return buf.getvalue()

        old = data("old", [{"c": "step"}])
        after = data("old", [])
        with self.assertRaises(ProofError):
            ensure_extension(old, after)
        with self.assertRaises(ProofError):
            ensure_extension(old, data("changed", []), shorten=True)
        self.assertEqual(ensure_extension(old, after, shorten=True), 1)

    @unittest.skipUnless(
        all(
            os.getenv(k)
            for k in (
                "FIRESTORE_EMULATOR_HOST",
                "VENTICORN_CHECKER",
                "VENTICORN_BASE_ZIP",
                "VENTICORN_BASE_CATALOG",
                "VENTICORN_TEST_ZIP",
            )
        ),
        "needs empty emulator, original and shortened fixtures",
    )
    def test_publish_checked_foundations(self):
        db = client("demo-venticorn")
        key = Ed25519PrivateKey.generate()
        checker = os.environ["VENTICORN_CHECKER"]
        old = Path(os.environ["VENTICORN_BASE_ZIP"])
        new = Path(os.environ["VENTICORN_TEST_ZIP"])
        meta = json.loads(Path(os.environ["VENTICORN_BASE_CATALOG"]).read_text())
        publish(db, checker, old, key, initialize=meta)
        ref = db.document(DOCUMENT)
        worker = LiveCatalog(db, checker, key.public_key())
        original = worker.current()
        with self.assertRaises(ProofError):
            publish(db, checker, new, key, foundations=ENTRIES)
        self.assertIs(worker.current(), original)
        receipt = publish(db, checker, new, key, foundations=ENTRIES, shorten=True)
        print(json.dumps(receipt), flush=True)
        lib = worker.current()
        self.assertEqual(lib.archive(), new.read_bytes())
        self.assertEqual(original.archive(), old.read_bytes())
        self.assertEqual(len(lib.theorems), len(meta["theorems"]))
        self.assertEqual(receipt["foundations_written"], 30)
        self.assertGreater(receipt["steps_removed"], 0)
        for group in receipt["parts_retired"]:
            self.assertFalse(ref.collection("parts").document(group).get().exists)
        entries = lib.catalog()["foundations"]
        self.assertEqual(len(entries), 30)
        self.assertEqual(
            sum(len(e.get("relatedTopics", [])) for e in entries.values()), 704
        )
        self.assertEqual(
            entries["equality-of-functions"]["relatedTopics"], [35, 75, 89]
        )
        self.assertEqual(publish(db, checker, new, key)["writes"], 0)
        self.assertEqual(
            publish(db, checker, new, key, foundations=ENTRIES, shorten=True)["writes"],
            0,
        )
        ref.collection("foundations").document(ENTRIES[0]["slug"]).delete()
        with self.assertRaisesRegex(ProofError, "read-back"):
            publish(db, checker, new, key, foundations=ENTRIES)


if __name__ == "__main__":
    unittest.main()
