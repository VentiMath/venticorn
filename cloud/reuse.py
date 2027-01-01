"""Instance-local evidence for overlapping scopes of one signed format-27 catalog."""

from dataclasses import dataclass, field
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import select
import subprocess
import time
import weakref
from tempfile import TemporaryFile
from threading import Lock

from cloud.proof_library import ProofError, ProverTimeout


@dataclass(frozen=True)
class Unit:
    identity: str
    checks: dict[str, int]
    private: dict[str, str] = field(default_factory=dict)
    # Read-only lookup for a standalone file that previously passed under
    # the stricter import visibility of its containing directory.
    standalone: str | None = None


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
    its identity. A package is still indivisible to its consumers. Internally
    a private implementation can also have evidence for the narrower set of
    inputs visible to it. Never use that evidence for a public import.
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
        private = {}
        standalone = None
        if key not in manifests and paths[key].parent != src:
            # An extracted tree can drop its interface. Only accept a prior
            # private proof from this same directory, never the reverse. Each
            # local edge must retain its full source and certificate closure.
            # External edges must still have identical whole-unit identities.
            parent = ".".join(paths[key].parent.relative_to(src).parts)
            context = []
            for d in sorted(links[key] - {key}):
                dep = result[group[d]]
                if paths[d].parent == paths[key].parent:
                    context.append((d, dep.standalone))
                else:
                    context.append((d, dep.identity))
            if all(digest is not None for _, digest in context):
                standalone = _member_key(config, parent, files[0], context)
        if key in manifests and len(counts) > 1:
            # A private proof can refer to its siblings, the public interface
            # (including its own), or another package. Use the full identity
            # across every public edge. A cycle disables reuse for this scope.
            internal = {m: (links[m] & counts.keys()) - {m} for m in counts}
            for m in TopologicalSorter(internal).static_order():
                context = []
                for d in sorted(links[m] - {m}):
                    if d in internal:
                        dep = private[d]
                    elif group[d] == key:
                        dep = identity
                    else:
                        dep = result[group[d]].identity
                    context.append((d, dep))
                file = (str(paths[m].relative_to(src)), sources[m], stores[m])
                private[m] = _member_key(config, key, file, context)
        result[key] = Unit(identity, counts, private, standalone)
    return result


def _member_key(config, package, file, context):
    payload = json.dumps(["private", package, *file, context], separators=(",", ":"))
    return sha256(config + payload.encode()).hexdigest()


def _stamp(path):
    st = path.stat()
    return st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns


@dataclass(frozen=True)
class ReplayPlan:
    identities: frozenset[str]
    targets: dict[str, int]
    contexts: dict[str, str]
    requested: dict[str, int]
    verified_siblings: frozenset[str] = frozenset()

    def repeat(self):
        # Keep the entire requested package even when all its proofs are known.
        return ReplayPlan(frozenset(), self.requested, self.contexts, self.requested)


def _stop(process):
    if process.poll() is None:
        process.kill()
    process.wait()
    process.stdin.close()
    process.stdout.close()


class ReplayWorker:
    """One private, serialized, bounded pipe per signed catalog.

    Only the service constructs requests. Neither user code nor generated
    certificates are admitted. A failed exchange drops all in-memory exports.
    """

    def __init__(self, helper):
        self.helper = helper
        self.process = None
        self.lock = Lock()
        self.sequence = 0

    def close(self):
        with self.lock:
            self._close()

    def _close(self):
        if self.process is not None:
            self.cleanup()
            self.process = None

    def _exchange(self, frame, timeout):
        proc = self.process
        if proc is None or proc.poll() is not None:
            self._close()
            proc = subprocess.Popen(
                [str(self.helper), "serve"],
                cwd="/",
                env={"HOME": "/", "PATH": os.defpath},
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                bufsize=0,
            )
            self.process = proc
            self.cleanup = weakref.finalize(self, _stop, proc)
            os.set_blocking(proc.stdin.fileno(), False)
        # Bound both writes and reads. Rust emits ordinary progress lines
        # before its single, numbered response, which can cross pipe buffers.
        deadline = time.monotonic() + timeout
        data = bytearray()
        while True:
            readers = [] if frame else [proc.stdout]
            writers = [proc.stdin] if frame else []
            left = deadline - time.monotonic()
            if left <= 0 or not any(select.select(readers, writers, [], left)[:2]):
                raise ProverTimeout("Replay worker timed out.")
            if frame:
                count = os.write(proc.stdin.fileno(), frame)
                frame = frame[count:]
            else:
                chunk = os.read(proc.stdout.fileno(), 65536)
                if not chunk or len(data) + len(chunk) > 2**20:
                    raise ProofError("Invalid replay worker output.")
                data.extend(chunk)
                if data.endswith(b"\n"):
                    last = data.splitlines()[-1]
                    marker = b"VENTICORN_REPLAY "
                    if last.startswith(marker):
                        return json.loads(
                            last[len(marker) :], object_pairs_hook=_unique
                        )

    def check(self, root, plan, *, timeout=660):
        with self.lock:
            self.sequence += 1
            frame = (
                json.dumps(
                    dict(
                        id=self.sequence,
                        root=str(root.resolve()),
                        contexts=plan.contexts,
                        targets=plan.targets,
                        verified_siblings=sorted(plan.verified_siblings),
                    )
                ).encode()
                + b"\n"
            )
            try:
                report = self._exchange(frame, timeout)
                if (
                    not isinstance(report, dict)
                    or type(report.get("id")) is not int
                    or report["id"] != self.sequence
                ):
                    raise ProofError("Unexpected replay response.")
                checks, hits = report["checks"], report["imports_reused"]
                if (
                    not plan.targets
                    or checks != plan.targets
                    or any(type(v) is not int for v in checks.values())
                    or type(hits) is not int
                    or not 0 <= hits <= len(plan.contexts) - len(checks)
                ):
                    raise ProofError("Incomplete prerequisite replay.")
                return sum(checks.values()), hits
            except (OSError, ValueError, KeyError, ProofError) as exc:
                self._close()
                if isinstance(exc, ProofError):
                    raise
                raise ProofError("Replay worker failed.") from exc


class SharedProofs:
    """Owned by one signed catalog. Only successful replay can add evidence."""

    def __init__(self, checker, helper):
        self.paths = tuple(Path(p).resolve(strict=True) for p in (checker, helper))
        self.stamps = tuple(map(_stamp, self.paths))
        self.lock = Lock()
        self.verified = set()
        self.worker = ReplayWorker(self.paths[1])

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
            return None
        with self.lock:
            known = self.verified.copy()
        targets, contexts = {}, {}
        siblings, identities = set(), set()
        for key, u in index.items():
            # Export identities always bind the whole public contract.
            contexts[key] = u.identity
            contexts.update(dict.fromkeys(u.checks, u.identity))
            identities.add(u.identity)
            identities.update(u.private.values())
            if entry["module"] in u.checks:
                requested = u.checks
                targets.update(requested)
            elif u.identity not in known and u.standalone not in known:
                reused = {m for m, digest in u.private.items() if digest in known}
                if len(reused) == len(u.checks):
                    # A new package still needs full signature validation. By
                    # selecting one implementation we also select its interface.
                    reused.remove(min(reused, key=lambda m: (u.checks[m], m)))
                siblings.update(reused)
                targets.update({m: n for m, n in u.checks.items() if m not in reused})
        return ReplayPlan(
            frozenset(identities), targets, contexts, requested, frozenset(siblings)
        )

    def publish(self, identities):
        self.validate()
        with self.lock:
            self.verified.update(identities)
