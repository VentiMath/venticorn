"""Instance-local evidence for overlapping scopes of one signed format-27 catalog."""

from dataclasses import dataclass
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryFile
from threading import Lock

from cloud.proof_library import ProofError, ProverTimeout


@dataclass(frozen=True)
class Unit:
    identity: str
    checks: dict[str, int]


def _unique(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("Duplicate key")
    return result


def _require(valid):
    if not valid:
        raise ValueError("Unsupported proof layout")


def units(root, metadata):
    """Bind every implementation to its *transitive* proof context.

    The root manifest describes many independent files. Validate it in full,
    then use the dependency closure of each file, not unrelated neighbors, in
    its identity. Explicit interface packages are indivisible.
    """
    src = root / "src"
    config = (root / "acorn.toml").read_bytes()
    _require(config == b"project_format_version = 27\n")
    packages = {src, *(f.parent for f in src.rglob("interface.ac"))}
    _require(
        {p / "certs/manifest.json" for p in packages} == set(src.rglob("manifest.json"))
    )
    paths, owner, group, sources, stores = {}, {}, {}, {}, {}
    for f in sorted(src.rglob("*.ac")):
        interface = f.name == "interface.ac"
        path = f.parent if interface else f.with_suffix("")
        name = ".".join(path.relative_to(src).parts)
        _require(name and name in metadata and name not in paths)
        package = next(d for d in f.parents if d in packages)
        key = name if package == src else ".".join(package.relative_to(src).parts)
        paths[name], owner[name], group[name] = f, package, key
        sources[name] = metadata[name]["source"]
        if not interface:
            data = (f.parent / "certs" / (f.stem + ".jsonl")).read_bytes()
            stores[name] = (
                sha256(data).hexdigest(),
                data.count(b"\n") + int(bool(data) and not data.endswith(b"\n")),
            )
    _require(paths.keys() == metadata.keys() and "prelude" in stores)
    imports, links = {}, {}
    for name, meta in metadata.items():
        imports[name] = set(meta["dependencies"]) | {"prelude"}
        links[name] = imports[name] | set(meta["certificate_dependencies"])
        _require(links[name] <= paths.keys())

    manifests = {}
    for folder in packages:
        raw = (folder / "certs/manifest.json").read_bytes()
        manifest = json.loads(raw, object_pairs_hook=_unique)
        members = {m for m in paths if owner[m] == folder}
        seen, todo = set(), list(members)
        while todo:
            m = todo.pop()
            if m not in seen:
                seen.add(m)
                todo.extend(imports[m])
        external = {group[m] for m in seen - members}
        expected = {
            "implementation": {
                str(paths[m].relative_to(folder)): sources[m]
                for m in members
                if m in stores
            },
            "dependencies": {k: sources[k] for k in external},
        }
        if folder != src:
            key = ".".join(folder.relative_to(src).parts)
            expected["interface"] = sources[key]
            manifests[key] = sha256(raw).hexdigest()
        _require(manifest == expected)

    graph = {k: set() for k in group.values()}
    members = {k: [] for k in graph}
    for name, key in group.items():
        members[key].append(name)
        graph[key].update(group[d] for d in links[name] if group[d] != key)
    result = {}
    for key in TopologicalSorter(graph).static_order():
        files = [
            (str(paths[m].relative_to(src)), sources[m], stores.get(m))
            for m in sorted(members[key])
        ]
        deps = [(k, result[k].identity) for k in sorted(graph[key])]
        payload = json.dumps(
            [key, manifests.get(key), files, deps], separators=(",", ":")
        )
        identity = sha256(config + payload.encode()).hexdigest()
        counts = {m: stores[m][1] for m in members[key] if m in stores}
        _require(counts)
        result[key] = Unit(identity, counts)
    return result


def _stamp(path):
    st = path.stat()
    return st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns


class SharedProofs:
    """Owned by one signed catalog. Only successful replay can add evidence."""

    def __init__(self, checker, helper):
        self.paths = tuple(Path(p).resolve(strict=True) for p in (checker, helper))
        self.stamps = tuple(map(_stamp, self.paths))
        self.lock = Lock()
        self.verified = set()

    def validate(self):
        if tuple(map(_stamp, self.paths)) != self.stamps:
            raise ProofError("Checker changed during catalog lifetime.")

    def _run(self, root, mode, targets=None):
        with TemporaryFile() as out:
            try:
                subprocess.run(
                    [str(self.paths[1]), mode],
                    cwd=root,
                    check=True,
                    input=json.dumps(targets).encode(),
                    stdout=out,
                    stderr=subprocess.DEVNULL,
                    env={"HOME": str(root), "PATH": os.defpath},
                    timeout=30 if mode == "inspect" else 660,
                )
            except subprocess.TimeoutExpired as exc:
                raise ProverTimeout("Proof worker timed out.") from exc
            except (OSError, subprocess.CalledProcessError) as exc:
                raise ProofError("Proof worker failed.") from exc
            if not 0 < out.tell() <= 2**20:
                raise ProofError("Invalid proof worker report.")
            out.seek(0)
            report = out.read().splitlines()[-1]
        prefix = b"VENTICORN_REPLAY "
        if not report.startswith(prefix):
            raise ProofError("Missing proof worker report.")
        try:
            value = json.loads(report[len(prefix) :], object_pairs_hook=_unique)
        except ValueError as exc:
            raise ProofError("Malformed proof worker report.") from exc
        if not isinstance(value, dict):
            raise ProofError("Unexpected proof worker report.")
        return value

    def plan(self, root, spec, entry):
        try:
            index = units(root, self._run(root, "inspect"))
            checks = {m: n for u in index.values() for m, n in u.checks.items()}
            _require(
                len(checks) == spec["implementations"]
                and sum(checks.values()) == spec["checks"]
            )
            _require(checks.get(entry["module"]) == entry["checks"])
        except (ValueError, KeyError, TypeError, ProofError):
            # An unsupported layout cannot participate, even after a full replay.
            return frozenset(), {}
        with self.lock:
            known = self.verified.copy()
        targets = {
            m: n
            for u in index.values()
            if entry["module"] in u.checks or u.identity not in known
            for m, n in u.checks.items()
        }
        return frozenset(u.identity for u in index.values()), targets

    def replay(self, root, targets):
        report = self._run(root, "check", sorted(targets))
        if (
            not targets
            or any(type(v) is not int for v in report.values())
            or report != targets
        ):
            raise ProofError("Incomplete prerequisite replay.")
        return sum(targets.values())

    def publish(self, identities):
        self.validate()
        with self.lock:
            self.verified.update(identities)
