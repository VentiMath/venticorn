"""The published import graph must select every prerequisite but no unrelated files."""

import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cloud.dependency_plan import INTERFACE, build_plan, closure, files_for
from cloud.proof_library import ProofError, ProverTimeout


class TestDependencyPlan(TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.checker = self.root / "venticorn"
        self.helper = self.root / "venticorn-replay"
        self.checker.touch()
        self.helper.touch()
        self.root = self.root / "project"
        self.report = {}
        self.write("LICENSE")
        self.write("acorn.toml", "project_format_version = 27\n")
        self.write("src/certs/manifest.json", "{}")
        self.module("prelude", ["core"])
        self.module("core")
        self.module("unused")
        self.module("extra")
        self.module("outside")
        self.module("numbers", interface=True)
        self.module("numbers.a", ["outside"])
        self.module("numbers.dir.b", certificate=["extra"])
        self.module("goal", ["numbers"], ["numbers", "extra"])

    def write(self, name, text=""):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def module(self, name, imports=(), certificate=(), *, interface=False):
        self.report[name] = dict(
            source="a" * 64,
            dependencies=list(imports),
            certificate_dependencies=list(certificate),
        )
        parts = name.split(".")
        if interface:
            parts.append("interface")
        path = Path("src", *parts)
        self.write(
            path.with_suffix(".ac"),
            "".join(f"from {i} import foo\n" for i in imports),
        )
        if interface:
            self.write(path.parent / "certs/manifest.json", "{}")
        else:
            steps = [{"c": f"lib({d}).foo"} for d in certificate]
            row = json.dumps({"goal": "g", "p": steps}) + "\n" if steps else ""
            self.write(path.parent / "certs" / (path.name + ".jsonl"), row)

    def plan(self):
        with (
            patch.dict(os.environ, {"VENTICORN_REPLAY": ""}),
            patch("cloud.reuse.SharedProofs._run", return_value=self.report) as run,
        ):
            plan = build_plan(self.root, str(self.checker))
            run.assert_called_once_with(self.root, "inspect")
        return json.loads(json.dumps(plan))

    def test_transitive_closure_includes_certificate_only_edges_and_prelude(self):
        plan = self.plan()
        self.assertEqual(plan["goal"], ["extra", "numbers"])
        self.assertEqual(plan["numbers"], [INTERFACE, "numbers.a", "numbers.dir.b"])
        self.assertEqual(plan["numbers.dir.b"], ["extra", "numbers"])
        self.assertEqual(closure(plan, []), {"prelude", "core"})
        self.assertEqual(closure(plan, ["goal"]), plan.keys() - {"unused"})
        whole = closure(plan, ["numbers"])
        self.assertEqual(whole, plan.keys() - {"unused", "goal"})
        self.assertEqual(closure(plan, "numbers.a"), whole)
        self.assertEqual(closure(plan, ["numbers.dir.b", "numbers"]), whole)

    def test_files_for_preserves_manifests_and_exact_posix_paths(self):
        plan = self.plan()
        self.assertEqual(
            files_for(["numbers", "numbers.dir.b", "goal"], plan),
            {
                "LICENSE",
                "acorn.toml",
                "src/certs/manifest.json",
                "src/numbers/interface.ac",
                "src/numbers/certs/manifest.json",
                "src/numbers/dir/b.ac",
                "src/numbers/dir/certs/b.jsonl",
                "src/goal.ac",
                "src/certs/goal.jsonl",
            },
        )
        self.assertEqual(
            files_for(plan, plan),
            {
                f.relative_to(self.root).as_posix()
                for f in self.root.rglob("*")
                if f.is_file()
            },
        )

    def test_invalid_names_and_missing_edges_fail_closed(self):
        plan = self.plan()
        for name in ("ghost", "../goal", "numbers..a", INTERFACE, 1, ["nested"]):
            with self.subTest(name=name), self.assertRaises(ProofError):
                closure(plan, [name])
            with self.subTest(name=name), self.assertRaises(ProofError):
                files_for([name], plan)
        for invalid in (
            {},
            {**plan, "prelude": [INTERFACE]},
            {**plan, "bad.name/../escape": []},
            {**plan, "certs.goal": []},
            {**plan, "bad": [None]},
            {**plan, "bad": "goal"},
            {**plan, "unused": ["missing"]},
            {**plan, "unused": ["goal", "goal"]},
            {**plan, "numbers": [INTERFACE, "numbers.a"]},
            {**plan, "numbers.a": ["outside"]},
            {**plan, "numbers.a": [INTERFACE, "numbers", "outside"]},
        ):
            with self.subTest(plan=invalid), self.assertRaises(ProofError):
                closure(invalid, ["goal"])
            with self.assertRaises(ProofError):
                files_for(["goal"], invalid)

    def test_source_inventory_mismatch_rejected(self):
        self.write("src/numbers/certs/orphan.jsonl")
        with self.assertRaises(ProofError):
            self.plan()

    def test_invalid_inspector_output_rejected(self):
        for deps in (None, "extra", ["missing"], [INTERFACE]):
            self.report["goal"]["certificate_dependencies"] = deps
            with self.subTest(deps=deps), self.assertRaises(ProofError):
                self.plan()

    def test_override_and_bounded_inspection(self):
        custom = self.helper.with_name("custom")
        custom.touch()
        with (
            patch.dict(os.environ, {"VENTICORN_REPLAY": str(custom)}),
            patch(
                "cloud.reuse.subprocess.run",
                side_effect=subprocess.TimeoutExpired("inspect", 30),
            ) as run,
            self.assertRaises(ProverTimeout),
        ):
            build_plan(self.root, str(self.checker))
        self.assertEqual(run.call_args.args[0], [str(custom.resolve()), "inspect"])
        self.assertEqual(run.call_args.kwargs["timeout"], 30)

    @skipUnless(
        os.environ.get("VENTICORN_REPLAY"), "Native replay inspector unavailable"
    )
    def test_native_parser_finds_certificate_only_edge(self):
        plan = build_plan(self.root, sys.executable)
        self.assertEqual(plan["numbers.dir.b"], ["extra", "numbers"])
        self.assertEqual(closure(plan, ["numbers.a"]), plan.keys() - {"goal", "unused"})
