"""Small format-27 projects testing the boundary of verified prerequisite reuse."""

from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cloud.reuse import units, ReplayPlan
from cloud.proof_library import ProofError


class TestProofReuse(TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.src = self.root / "src"
        (self.root / "acorn.toml").write_text("project_format_version = 27\n")
        self.metadata = {}
        self.manifests = {"": {"implementation": {}, "dependencies": {}}}
        self.module("prelude", count=0)
        self.module("basic")
        self.module("middle", deps=["basic"])
        self.module("goal", deps=["middle"])
        self.module("neighbor")

    def module(self, name, deps=(), count=1, *, interface=False, revision=""):
        parts = name.split(".")
        if interface:
            parts.append("interface")
        rel = Path(*parts).with_suffix(".ac")
        file = self.src / rel
        file.parent.mkdir(parents=True, exist_ok=True)
        content = "".join(f"import {dep}\n" for dep in deps) + f"// {name} {revision}\n"
        file.write_text(content)
        # Simulate the inspector's opaque 64-digit content hash.
        source = sha256(content.encode()).hexdigest()
        self.metadata[name] = dict(
            source=source, dependencies=list(deps), certificate_dependencies=[]
        )
        if interface:
            self.manifests[name] = {
                "interface": source,
                "implementation": {},
                "dependencies": {"prelude": self.metadata["prelude"]["source"]},
            }
            self.manifests[""]["dependencies"][name] = source
            return
        package = parts[0] if parts[0] in self.manifests else ""
        key = rel.relative_to(package).as_posix() if package else rel.as_posix()
        self.manifests[package]["implementation"][key] = source
        store = file.parent / "certs" / (file.stem + ".jsonl")
        store.parent.mkdir(parents=True, exist_ok=True)
        store.write_text(
            "".join(json.dumps({"goal": f"g{i}", "p": []}) + "\n" for i in range(count))
        )

    def snapshot(self):
        for package, manifest in self.manifests.items():
            path = self.src / package / "certs/manifest.json"
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(json.dumps(manifest))
        return units(self.root, self.metadata)

    def changed(self, before):
        after = self.snapshot()
        return {k for k, v in before.items() if after[k].identity != v.identity}

    def test_certificate_change_propagates_without_changing_counts(self):
        before = self.snapshot()
        self.assertEqual(before["basic"].checks, {"basic": 1})
        (self.src / "certs/basic.jsonl").write_text(
            '{"goal":"g0","p":[{"c":"false"}]}\n'
        )
        self.assertEqual(self.changed(before), {"basic", "middle", "goal"})

    def test_prelude_change_invalidates_every_unit_including_zero_check_modules(self):
        self.package()
        before = self.snapshot()
        self.assertEqual(before["prelude"].checks, {"prelude": 0})
        self.module("prelude", count=0, revision="new")
        self.manifests["pkg"]["dependencies"]["prelude"] = self.metadata["prelude"][
            "source"
        ]
        self.assertEqual(self.changed(before), set(before))

    def test_unrelated_new_module_preserves_existing_identities(self):
        before = self.snapshot()
        self.module("another", deps=["basic"])
        self.assertEqual(self.changed(before), set())
        self.metadata = dict(reversed(list(self.metadata.items())))
        self.assertEqual(self.changed(before), set())

    def test_certificate_reference_is_a_dependency(self):
        self.metadata["middle"]["certificate_dependencies"] = ["neighbor"]
        before = self.snapshot()
        self.module("neighbor", revision="updated")
        self.assertEqual(self.changed(before), {"neighbor", "middle", "goal"})

    def test_missing_import_or_certificate_link_rejects_reuse(self):
        for key in ["dependencies", "certificate_dependencies"]:
            with self.subTest(key=key):
                self.metadata["basic"][key] = ["unknown"]
                with self.assertRaises(ValueError):
                    self.snapshot()
                self.metadata["basic"][key] = []

    def test_dependency_cycle_rejects_reuse(self):
        self.metadata["basic"]["dependencies"] = ["goal"]
        with self.assertRaises(ValueError):
            self.snapshot()

    def test_stale_or_missing_manifest_entry_rejects_reuse(self):
        implementation = self.manifests[""]["implementation"]
        implementation["basic.ac"] = "0" * 64
        with self.assertRaises(ValueError):
            self.snapshot()
        del implementation["basic.ac"]
        with self.assertRaises(ValueError):
            self.snapshot()

    def test_malformed_manifest_rejects_reuse(self):
        self.snapshot()
        path = self.src / "certs/manifest.json"
        original = path.read_text()
        for bad in ("{", '{"dependencies": {}, ' + original[1:]):
            with self.subTest(manifest=bad), self.assertRaises(ValueError):
                path.write_text(bad)
                units(self.root, self.metadata)

    def test_ambiguous_module_and_package_reject_reuse(self):
        self.module("pkg")
        self.package()
        with self.assertRaises(ValueError):
            self.snapshot()

    def test_unsupported_project_format_rejects_reuse(self):
        (self.root / "acorn.toml").write_text("project_format_version = 28\n")
        with self.assertRaises(ValueError):
            self.snapshot()

    def package(self):
        self.module("pkg", interface=True)
        self.module("pkg.first", count=2)
        self.module("pkg.second", deps=["pkg.first"])
        self.module("consumer", deps=["pkg"])

    def test_package_is_one_unit_with_all_implementations(self):
        self.package()
        before = self.snapshot()
        self.assertEqual(before["pkg"].checks, {"pkg.first": 2, "pkg.second": 1})
        self.assertNotIn("pkg.first", before)
        self.module("pkg.third", count=0)
        self.assertEqual(self.changed(before), {"pkg", "consumer"})

    def test_package_sibling_certificate_change_invalidates_consumer(self):
        self.package()
        before = self.snapshot()
        (self.src / "pkg/certs/second.jsonl").write_text(
            '{"goal":"g0","p":[{"c":"false"}]}\n'
        )
        self.assertEqual(self.changed(before), {"pkg", "consumer"})

    def test_package_implementation_dependency_invalidates_consumer(self):
        self.package()
        self.module("pkg.second", deps=["pkg.first", "basic"])
        self.manifests["pkg"]["dependencies"]["basic"] = self.metadata["basic"][
            "source"
        ]
        before = self.snapshot()
        (self.src / "certs/basic.jsonl").write_text(
            '{"goal":"g0","p":[{"c":"false"}]}\n'
        )
        self.assertEqual(
            self.changed(before), {"basic", "middle", "goal", "pkg", "consumer"}
        )

    def test_cyclic_package_evidence_rejects_reuse(self):
        self.package()
        self.metadata["pkg.second"]["certificate_dependencies"] = ["consumer"]
        with self.assertRaises(ValueError):
            self.snapshot()

    def test_stale_interface_hash_in_consuming_manifest_rejects_reuse(self):
        self.package()
        self.manifests[""]["dependencies"]["pkg"] = "0" * 64
        with self.assertRaises(ValueError):
            self.snapshot()

    def test_package_interface_change_invalidates_consumer(self):
        self.package()
        before = self.snapshot()
        self.module("pkg", interface=True, revision="new")
        self.module("pkg.first", count=2)
        self.module("pkg.second", deps=["pkg.first"])
        self.assertEqual(self.changed(before), {"pkg", "consumer"})

    def test_sibling_keys_follow_both_imports_and_certificate_edges(self):
        self.package()
        self.module("pkg.third")
        self.metadata["pkg.third"]["certificate_dependencies"] = ["pkg.second"]
        self.module("pkg.unrelated")
        before = self.snapshot()["pkg"].private
        self.module("pkg.first", count=2, revision="changed")
        after = self.snapshot()["pkg"].private
        self.assertEqual(
            {k for k in before if before[k] != after[k]},
            {"pkg.first", "pkg.second", "pkg.third"},
        )

    def test_member_using_own_interface_depends_on_every_sibling(self):
        self.package()
        self.module("pkg.reader", deps=["pkg"])
        self.module("pkg.unrelated")
        before = self.snapshot()["pkg"].private
        self.module("pkg.unrelated", revision="changed")
        after = self.snapshot()["pkg"].private
        self.assertNotEqual(before["pkg.reader"], after["pkg.reader"])
        self.assertEqual(before["pkg.first"], after["pkg.first"])
        self.assertEqual(before["pkg.second"], after["pkg.second"])

    def test_private_cycle_cannot_authorize_partial_replay(self):
        self.package()
        self.metadata["pkg.first"]["certificate_dependencies"] = ["pkg.second"]
        with self.assertRaises(ValueError):
            self.snapshot()

    def test_unrelated_public_package_change_rechecks_contract_and_consumer(self):
        from cloud.reuse import SharedProofs

        self.package()
        store = SharedProofs(sys.executable, sys.executable)

        def plan(name):
            index = self.snapshot()
            counts = {m: v for u in index.values() for m, v in u.checks.items()}
            spec = dict(implementations=len(counts), checks=sum(counts.values()))
            with patch.object(store, "_run", return_value=self.metadata):
                return store.plan(
                    self.root, spec, dict(module=name, checks=counts[name])
                )

        initial = plan("goal")
        self.assertFalse(initial.verified_siblings)
        store.publish(initial.identities)
        self.module("pkg", interface=True, revision="new")
        self.module("pkg.first", count=2)
        self.module("pkg.second", deps=["pkg.first"])
        update = plan("goal")
        self.assertEqual(update.verified_siblings, {"pkg.first"})
        self.assertEqual(update.targets, {"goal": 1, "pkg.second": 1, "consumer": 1})
        self.assertEqual(update.repeat().targets, {"goal": 1})
        self.assertFalse(update.repeat().verified_siblings)
        direct = plan("pkg.second")
        self.assertEqual(
            direct.targets, {"consumer": 1, "pkg.first": 2, "pkg.second": 1}
        )
        self.assertFalse(direct.verified_siblings)
        self.module("pkg.third", count=0)
        update = plan("goal")
        self.assertEqual(update.verified_siblings, {"pkg.first", "pkg.second"})
        self.assertEqual(update.targets, {"goal": 1, "pkg.third": 0, "consumer": 1})

    def test_distinct_packages_keep_distinct_private_keys(self):
        self.package()
        before = self.snapshot()
        self.module("external", interface=True)
        self.module("external_user", deps=["external"])
        self.module("external.first")
        self.module("external.second", deps=["external.first"])
        self.module("pkg.second", deps=["pkg.first", "external"])
        self.manifests["pkg"]["dependencies"]["external"] = self.metadata["external"][
            "source"
        ]
        after = self.snapshot()
        self.assertEqual(
            before["pkg"].private["pkg.first"], after["pkg"].private["pkg.first"]
        )
        self.module("external.second", deps=["external.first"], revision="changed")
        latest = self.snapshot()
        self.assertNotEqual(
            after["pkg"].private["pkg.second"], latest["pkg"].private["pkg.second"]
        )

    def test_flat_extraction_reuses_only_private_to_standalone(self):
        from cloud.reuse import SharedProofs

        self.module("pkg.first", count=2)
        self.module("pkg.second", deps=["pkg.first"])
        self.module("pkg.end")
        self.metadata["pkg.end"]["certificate_dependencies"] = ["pkg.second"]
        flat = self.snapshot()
        for name in ("first", "second", "end"):
            self.manifests[""]["implementation"].pop(f"pkg/{name}.ac")
        self.package()
        self.module("pkg.end")
        self.metadata["pkg.end"]["certificate_dependencies"] = ["pkg.second"]
        package = self.snapshot()

        def plan(store, index, name="goal"):
            counts = {m: v for u in index.values() for m, v in u.checks.items()}
            spec = dict(implementations=len(counts), checks=sum(counts.values()))
            with (
                patch.object(store, "_run"),
                patch("cloud.reuse.units", return_value=index),
            ):
                return store.plan(
                    self.root, spec, dict(module=name, checks=counts[name])
                )

        store = SharedProofs(sys.executable, sys.executable)
        store.publish(plan(store, package).identities)
        self.assertEqual(plan(store, flat).targets, {"goal": 1})
        self.assertEqual(plan(store, flat, "pkg.end").targets, {"pkg.end": 1})
        self.module("pkg.first", count=2, revision="changed")
        revised = self.snapshot()
        other = SharedProofs(sys.executable, sys.executable)
        other.publish(plan(other, revised).identities)
        expected = {"pkg.first": 2, "pkg.second": 1, "pkg.end": 1, "goal": 1}
        self.assertEqual(plan(other, flat).targets, expected)
        inverse = SharedProofs(sys.executable, sys.executable)
        inverse.publish(plan(inverse, flat).identities)
        self.assertEqual(plan(inverse, package).targets, {**expected, "consumer": 1})


class TestPublication(TestCase):
    """No proof status escapes the signed catalog or a failing request."""

    def setUp(self):
        from cloud.reuse import SharedProofs
        from cloud.extended import Extended

        self.store = SharedProofs(sys.executable, sys.executable)
        self.entry = dict(
            number=2,
            module="top100.theorem_002_example",
            goals=["final"],
            checks=1,
            fresh_search=True,
        )
        spec = dict(sha256="signed", checks=5, implementations=2, theorems=[self.entry])
        self.view = Extended(spec, sys.executable, None)
        self.view.shared = self.store
        self.view.archive = Mock(return_value=b"signed")
        unpack = patch("cloud.extended.unpack")
        self.addCleanup(unpack.stop)
        unpack.start()

    def plan(self, key="checked"):
        name = self.entry["module"]
        return ReplayPlan(
            frozenset({key}), {name: 1}, {name: key, "dependency": "dep"}, {name: 1}
        )

    def test_strict_evidence_and_exact_repeat_are_separate(self):
        with (
            patch.object(
                self.store,
                "plan",
                return_value=self.plan(),
            ),
            patch.object(self.store.worker, "check", return_value=(1, 1)) as native,
            patch.object(self.view, "replay", return_value=1) as pinned,
        ):
            first = self.view.check(2)
            self.assertEqual(
                (first["reuse"], first["shared_checks"], first["replayed_now"]),
                ("shared", 4, 1),
            )
            self.assertEqual(self.store.verified, {"checked"})
            repeat = self.view.check(2)
            self.assertEqual(
                (repeat["reuse"], repeat["shared_checks"], repeat["replayed_now"]),
                ("project", 0, 1),
            )
            self.assertEqual(native.call_count, 2)
            self.assertEqual(native.call_args.args[1], self.plan().repeat())
            self.assertEqual(repeat["imports_reused"], 1)
            pinned.assert_not_called()

    def test_failed_replay_does_not_publish_or_retry(self):
        self.store.publish({"prior"})
        with (
            patch.object(self.store, "plan", return_value=self.plan("new")),
            patch.object(self.view, "replay") as full,
        ):
            name = self.entry["module"]
            for report in (
                {},
                {name: True},
                {"bad": 1},
                {name: 1, "extra": 0},
                {name: 0},
            ):
                with (
                    patch.object(
                        self.store.worker,
                        "_exchange",
                        return_value={
                            "id": self.store.worker.sequence + 1,
                            "checks": report,
                            "imports_reused": 0,
                        },
                    ),
                    self.assertRaises(ProofError),
                ):
                    self.view.check(2)
                self.assertFalse(self.view.verified)
                self.assertEqual(self.store.verified, {"prior"})
            full.assert_not_called()

    def test_inspection_failure_falls_back_without_sharing(self):
        with (
            patch.object(self.store, "_run", side_effect=ProofError()),
            patch.object(self.view, "replay", return_value=5),
        ):
            result = self.view.check(2)
            self.assertEqual((result["replayed_now"], result["reuse"]), (5, "none"))
            self.assertTrue(self.view.verified)
            self.assertFalse(self.store.verified)

    def test_failed_generation_never_seeds_the_worker(self):
        def materialize(root, *_):
            store = root / "src/top100/certs/theorem_002_example.jsonl"
            store.parent.mkdir(parents=True)
            store.write_text("original")

        with (
            patch("cloud.extended.unpack", side_effect=materialize),
            patch.object(self.store, "plan", return_value=self.plan("new")),
            patch.object(self.store.worker, "check", return_value=(1, 0)),
            patch.object(self.store.worker, "close") as release,
            patch("cloud.extended._run", side_effect=ProofError()),
            self.assertRaises(ProofError),
        ):
            self.view.check(2, prove=True)
        release.assert_called_once_with()
        self.assertFalse(self.store.verified)
        self.assertFalse(self.view.verified)

    def test_helper_replacement_invalidates_reuse(self):
        self.view.verified = True
        with patch("cloud.reuse._stamp", return_value=0), self.assertRaises(ProofError):
            self.view.check(2)

    def test_catalogs_and_general_audits_are_isolated(self):
        from cloud.extended import Extended

        index = dict(self.view.spec, scopes={"2": self.view.spec})
        with patch.dict("os.environ", VENTICORN_REPLAY=sys.executable):
            a, b = [
                Extended.from_catalog(None, None, index, sys.executable)
                for _ in range(2)
            ]
        a.select(2).shared.publish({"checked"})
        self.assertFalse(b.select(2).shared.verified)
        self.assertIsNone(a.shared)
        a.archive = Mock(return_value=b"signed")
        with patch.object(a, "replay", return_value=5) as full:
            for _ in range(2):
                self.assertEqual(a.check()["replayed_now"], 5)
            self.assertEqual(full.call_count, 2)

    def test_warm_proof_still_checks_signed_target_and_fails_closed(self):
        with (
            patch.object(self.store, "plan", return_value=self.plan()),
            patch.object(
                self.store.worker,
                "check",
                side_effect=[(1, 0), ProofError("bad certificate")],
            ) as helper,
            patch.object(self.view, "replay") as fallback,
        ):
            self.view.check(2)
            with self.assertRaises(ProofError):
                self.view.check(2)
            self.assertEqual(helper.call_count, 2)
            self.assertFalse(helper.call_args.args[1].identities)
            fallback.assert_not_called()

    def test_mismatched_worker_response_rejected(self):
        w = self.store.worker
        for reply in [
            None,
            {},
            {"id": 0},
            {"id": 3, "checks": self.plan().targets, "imports_reused": False},
            {"id": 4, "checks": self.plan().targets, "imports_reused": 2},
        ]:
            with (
                self.subTest(reply=reply),
                patch.object(w, "_exchange", return_value=reply),
                self.assertRaises(ProofError),
            ):
                w.check(Path("."), self.plan())

    def test_package_repeat_keeps_siblings_and_interface(self):
        from cloud.reuse import Unit

        name = self.entry["module"]
        package = {name: 1, "top100.other": 1}
        spec = dict(self.view.spec, implementations=3)
        index = {
            "top100": Unit("package", package),
            "dependency": Unit("dep", {"dependency": 3}),
        }
        with (
            patch.object(self.store, "_run"),
            patch("cloud.reuse.units", return_value=index),
        ):
            plan = self.store.plan(None, spec, self.entry)
        self.assertEqual(plan.targets, {**package, "dependency": 3})
        self.assertEqual(plan.contexts["top100"], plan.contexts["top100.other"])
        self.assertEqual(plan.repeat().targets, package)
        self.assertFalse(plan.repeat().identities)


class TestReplayPipe(TestCase):
    def setUp(self):
        from cloud.reuse import ReplayWorker

        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.binary = self.root / "testworker"
        self.worker = ReplayWorker(self.binary)
        self.addCleanup(self.worker.close)
        self.plan = ReplayPlan(
            frozenset({"unit"}), {"theorem": 1}, {"theorem": "unit"}, {"theorem": 1}
        )

    def program(self, body):
        self.binary.write_text(
            "#!" + sys.executable + "\nimport json,sys,time\n"
            "for line in sys.stdin:\n"
            "    req=json.loads(line)\n"
            "    " + body + "\n"
        )
        self.binary.chmod(0o700)

    def test_worker_exit_drops_exports_and_next_call_restarts(self):
        self.program("sys.exit(1)")
        with self.assertRaises(ProofError):
            self.worker.check(self.root, self.plan)
        self.assertIsNone(self.worker.process)
        self.program(
            "print('checking...',flush=True)\n"
            "    print('VENTICORN_REPLAY',json.dumps(dict(id=req['id'],checks=req['targets'],imports_reused=0)),flush=True)"
        )
        self.assertEqual(self.worker.check(self.root, self.plan), (1, 0))
        proc = self.worker.process
        self.assertEqual(self.worker.check(self.root, self.plan), (1, 0))
        self.assertIs(proc, self.worker.process)
        self.worker.close()
        self.assertIsNotNone(proc.poll())

    def test_worker_timeout_is_bounded(self):
        from cloud.proof_library import ProverTimeout

        self.program("time.sleep(60)")
        exchange = self.worker._exchange
        with (
            patch.object(
                self.worker,
                "_exchange",
                side_effect=lambda frame, _: exchange(frame, 0.25),
            ),
            self.assertRaises(ProverTimeout),
        ):
            self.worker.check(self.root, self.plan)
        self.assertIsNone(self.worker.process)

    def test_duplicate_worker_fields_are_rejected(self):
        self.program(
            """print('VENTICORN_REPLAY {"id":1,"checks":{"theorem":0,"theorem":1},"imports_reused":0}',flush=True)"""
        )
        with self.assertRaises(ProofError):
            self.worker.check(self.root, self.plan)
        self.assertIsNone(self.worker.process)
