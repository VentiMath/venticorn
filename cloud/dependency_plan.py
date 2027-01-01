"""Publish and traverse the compact project's signed module dependency index."""

from collections.abc import Iterable
import os
from pathlib import Path
import re

from cloud.proof_library import ProofError


# A marker outside the Acorn module alphabet keeps the index JSON-friendly.
INTERFACE = "@interface"
_NAME = re.compile(r"[a-z_][a-z0-9_]*(?:\.[a-z_][a-z0-9_]*)*")
_REQUIRED = frozenset({"LICENSE", "acorn.toml", "src/certs/manifest.json"})


def _require(ok):
    if not ok:
        raise ProofError("Invalid dependency plan.")


def _packages(plan):
    """Check the graph before deriving paths, including both directions of each package."""
    _require(isinstance(plan, dict) and "prelude" in plan)
    packages = set()
    for name, edges in plan.items():
        _require(isinstance(name, str) and _NAME.fullmatch(name))
        _require("certs" not in name.split(".") and name.split(".")[-1] != "interface")
        _require(isinstance(edges, list) and all(isinstance(d, str) for d in edges))
        _require(edges == sorted(set(edges)))
        _require(all(d == INTERFACE or d in plan for d in edges))
        if INTERFACE in edges:
            packages.add(name)
    _require("prelude" not in packages)
    for name in plan:
        parent = name.rpartition(".")[0]
        while parent:
            if parent in packages:
                _require(name not in packages)
                _require(name in plan[parent] and parent in plan[name])
            parent = parent.rpartition(".")[0]
    return packages


def _names(plan, roots):
    if isinstance(roots, str):
        roots = [roots]
    if not isinstance(roots, Iterable):
        raise ProofError("Expected module names.")
    for name in roots:
        if not isinstance(name, str) or name not in plan:
            raise ProofError("Unknown proof module.")
        yield name


def closure(plan: dict[str, list[str]], roots: Iterable[str]) -> frozenset[str]:
    """Return the whole import and certificate closure, including the implicit prelude."""
    _packages(plan)
    pending = ["prelude", *_names(plan, roots)]
    seen = set()
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(d for d in plan[name] if d != INTERFACE)
    return frozenset(seen)


def files_for(modules: Iterable[str], plan: dict[str, list[str]]) -> frozenset[str]:
    """Map an already selected set of modules to exactly its project-relative files."""
    packages = _packages(plan)
    files = set(_REQUIRED)
    for name in _names(plan, modules):
        path = "src/" + name.replace(".", "/")
        if name in packages:
            files.update((path + "/interface.ac", path + "/certs/manifest.json"))
        else:
            parent, _, stem = path.rpartition("/")
            files.update((path + ".ac", f"{parent}/certs/{stem}.jsonl"))
    return frozenset(files)


def root_imports(plan, modules, source_edges):
    """Package hashes used by source files owned by the project root.

    A package imported only by the temporary submission is present on disk
    but does not belong in the root manifest of the saved project.
    """
    packages = _packages(plan)
    todo = [
        m
        for m in modules
        if m not in packages and not any(m.startswith(p + ".") for p in packages)
    ]
    seen = set()
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(source_edges.get(name, plan[name]))
    _require(seen <= modules)
    return seen & packages


def build_plan(root: Path, checker: str, *, source_edges=None) -> dict[str, list[str]]:
    """Use the native parser on publication only, never on each HTTP request."""
    from cloud.reuse import SharedProofs

    root = Path(root)
    helper = os.environ.get("VENTICORN_REPLAY") or Path(checker).with_name(
        "venticorn-replay"
    )
    try:
        files = set()
        for path in root.rglob("*"):
            _require(not path.is_symlink())
            if not path.is_dir():
                _require(path.is_file())
                files.add(path.relative_to(root).as_posix())
        # Reuse the replay worker's timeout, report size limit and duplicate-key checks.
        report = SharedProofs(checker, helper)._run(root, "inspect")
        graph = {}
        for name, info in report.items():
            _require(isinstance(info, dict))
            deps = set()
            for key in ("dependencies", "certificate_dependencies"):
                names = info.get(key)
                _require(isinstance(names, list))
                _require(all(isinstance(d, str) and d in report for d in names))
                deps.update(names)
            graph[name] = deps
        # An interface is a single unit for replay. Importing one member, or
        # the public name, needs every sibling and all of their prerequisites.
        for name, edges in graph.items():
            if "src/" + name.replace(".", "/") + "/interface.ac" in files:
                edges.add(INTERFACE)
                for member in graph:
                    if member.startswith(name + "."):
                        edges.add(member)
                        graph[member].add(name)
        plan = {name: sorted(graph[name]) for name in sorted(graph)}
        _require(files == files_for(plan, plan))
        if source_edges is not None:
            source_edges.update(
                {
                    name: sorted(set(info["dependencies"]))
                    for name, info in report.items()
                    if sorted(set(info["dependencies"])) != plan[name]
                }
            )
        return plan
    except (OSError, ValueError, RuntimeError) as exc:
        raise ProofError("Unable to inspect proof project.") from exc
