"""A lazily loaded, strictly checked project within the signed live catalog."""

from hashlib import sha256
import io
import json
import lzma
import os
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from threading import Lock
import time
from zipfile import ZipFile, ZIP_STORED

from cloud.reuse import SharedProofs
from cloud.proof_library import ProofError, _run

LIMIT = 8 * 1024**2
EXPANDED = 168 * 1024**2
PAGE = 850 * 1024
READ = dict(timeout=25, retry=None)


def digest(data):
    return sha256(data).hexdigest()


def verify_data(data, spec):
    if (
        not isinstance(data, bytes)
        or not 0 < len(data) == spec["bytes"] <= LIMIT
        or digest(data) != spec["sha256"]
    ):
        raise ProofError("Invalid extended proof data.")
    return data


def parts(data):
    return [data[i : i + PAGE] for i in range(0, len(data), PAGE)]


def page_ids(spec):
    n = spec["bytes"]
    split = spec.get("split", 0)
    if not 0 <= split < n <= LIMIT:
        raise ProofError("Invalid proof size.")
    count = (split + PAGE - 1) // PAGE + (n - split + PAGE - 1) // PAGE
    ids = spec.get("blocks", list(range(count)))
    if (
        len(ids) != count
        or len(spec["pages"]) != count
        or any(type(i) is not int or not 0 <= i < 100 for i in ids)
        or len(set(ids)) != count
    ):
        raise ProofError("Invalid page count.")
    return ids


def get_data(db, ref, spec, cache=None):
    if cache is None:
        cache = {}
    refs = [ref.collection("extended").document(f"data{i:02d}") for i in page_ids(spec)]
    pages = {p.id: cache[h] for p, h in zip(refs, spec["pages"]) if h in cache}
    missing = [p for p in refs if p.id not in pages]
    for item in db.get_all(missing, **READ) if missing else ():
        chunk = item.get("data") if item.exists else None
        if not isinstance(chunk, bytes) or not 0 < len(chunk) <= PAGE:
            raise ProofError("Missing proof data.")
        pages[item.id] = chunk
    if (
        set(pages) != {p.id for p in refs}
        or [digest(pages[p.id]) for p in refs] != spec["pages"]
    ):
        raise ProofError("Extended proof page mismatch.")
    data = verify_data(b"".join(pages[p.id] for p in refs), spec)
    cache.update({h: pages[p.id] for p, h in zip(refs, spec["pages"])})
    return data


def inventory(root, entries):
    """Recompute the signed statement inventory from the exact unpacked files."""
    src = root / "src"
    if (root / "acorn.toml").read_bytes() != b"project_format_version = 27\n" or not (
        root / "LICENSE"
    ).is_file():
        raise ProofError("Incomplete project metadata.")
    mods = {}
    stores = set()
    count = 0
    for f in src.rglob("*.ac"):
        if re.search(r"\baxiom\b", re.sub(r"//[^\n]*", "", f.read_text())):
            raise ProofError("Explicit axiom.")
        if f.name == "interface.ac":
            continue
        mod = ".".join(f.relative_to(src).with_suffix("").parts)
        c = f.parent / "certs" / (f.stem + ".jsonl")
        if not c.is_file() or mod == "submission":
            raise ProofError("Invalid proof module.")
        with c.open("rb") as inp:
            number = sum(1 for _ in inp)
        stores.add(c)
        mods[mod] = (f, c, number)
        count += number
    if stores != set(src.rglob("*.jsonl")) or not mods or not count:
        raise ProofError("Proof inventory mismatch.")
    results = []
    for k, (name, mod, goals) in sorted(entries.items(), key=lambda item: int(item[0])):
        if (
            str(int(k)) != k
            or not 1 <= int(k) <= 100
            or mod not in mods
            or not goals
            or len(goals) != len(set(goals))
        ):
            raise ProofError("Invalid reference.")
        file, cert, n = mods[mod]
        code = file.read_text()
        names = [json.loads(line)["goal"] for line in cert.read_bytes().splitlines()]
        if any(
            names.count(g) != 1
            or not re.search(r"^theorem " + re.escape(g) + r"\b", code, re.M)
            for g in goals
        ):
            raise ProofError("Missing named proof.")
        if mod.startswith("top100.") and (
            not mod.startswith(f"top100.theorem_{int(k):03d}_")
            or names[-1] != goals[-1]
        ):
            raise ProofError("Wrong final theorem.")
        results.append(
            dict(
                number=int(k),
                name=name,
                module=mod,
                goals=goals,
                checks=n,
                imports=sorted(
                    set(re.findall(r"^(?:from|import) ([\w.]+)", code, re.M))
                ),
                fresh_search=mod.startswith("top100."),
            )
        )
    if {v["module"] for v in results if v["module"].startswith("top100.")} != {
        m for m in mods if m.startswith("top100.")
    }:
        raise ProofError("Unlisted Top 100 module.")
    return dict(format=27, checks=count, implementations=len(mods), theorems=results)


def unpack(root, data, spec):
    verify_data(data, spec)
    split = spec.get("split", 0)
    if not 0 <= split < len(data):
        raise ProofError("Invalid stream boundary.")
    stream = b""
    # Each view joins a common run of ZIP records to its own directory and
    # manifest. Never decompress a different view or accept trailing bytes.
    for block in [data[:split], data[split:]] if split else [data]:
        raw = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=32 * 1024**2)
        try:
            stream += raw.decompress(block, max_length=EXPANDED + 1 - len(stream))
        except lzma.LZMAError as exc:
            raise ProofError("Corrupt proof data.") from exc
        if not raw.eof or raw.unused_data or len(stream) > EXPANDED:
            raise ProofError("Invalid proof data stream.")
    if digest(stream) != spec["project_sha256"]:
        raise ProofError("Extended proof archive mismatch.")
    with ZipFile(io.BytesIO(stream)) as z:
        seen = set()
        size = 0
        for e in z.infolist():
            name = e.filename
            size += e.file_size
            if (
                size > EXPANDED
                or e.compress_type != ZIP_STORED
                or name in seen
                or len(seen) >= 1100
                or e.external_attr >> 28 != 8
            ):
                raise ProofError("Unexpected archive entry.")
            if name not in ("LICENSE", "acorn.toml") and not re.fullmatch(
                r"src/(?:[a-z0-9_]+/)*(?:[a-z0-9_]+\.ac|certs/(?:manifest\.json|[a-z0-9_]+\.jsonl))",
                name,
            ):
                raise ProofError("Unsafe path.")
            if "/certs/" in name and name.endswith(".ac"):
                raise ProofError("Invalid certificate.")
            seen.add(name)
            p = root / name
            p.parent.mkdir(exist_ok=True, parents=True)
            with p.open("xb") as out:
                out.write(z.read(e))
    entries = {
        str(t["number"]): [t["name"], t["module"], t["goals"]] for t in spec["theorems"]
    }
    actual = inventory(root, entries)
    if actual != {k: spec[k] for k in actual} or size != spec["expanded_bytes"]:
        raise ProofError("Signed inventory mismatch.")


class Extended:
    def __init__(self, spec, checker, load):
        self.spec = spec
        self.checker = checker
        self.load = load
        self.entries = {t["number"]: t for t in spec["theorems"]}
        self.scopes = {}
        self.lock = Lock()
        self.load_lock = Lock()
        self.data = None
        self.verified = False
        self.shared = None
        self.repeat_plan = None
        self.audit_worker = None

    @classmethod
    def from_catalog(cls, db, ref, spec, checker):
        pages = {}

        def create(descriptor):
            return cls(
                descriptor, checker, lambda: get_data(db, ref, descriptor, pages)
            )

        main = create(spec)
        helper = os.environ.get("VENTICORN_REPLAY")
        shared = (
            SharedProofs(checker, helper) if helper and spec.get("scopes") else None
        )
        if shared:
            # Only one memory-intensive replay at a time on the small instance.
            # Downloads, details and compact requests remain independent.
            main.audit_worker = shared.worker
        for k, descriptor in spec.get("scopes", {}).items():
            number = int(k)
            if (
                k != str(number)
                or number not in main.entries
                or descriptor.get("scopes")
                or descriptor["theorems"] != [main.entries[number]]
            ):
                raise ProofError("Mismatched proof scope.")
            main.scopes[number] = create(descriptor)
            main.scopes[number].shared = shared
            if shared:
                main.scopes[number].lock = main.lock
        return main

    def select(self, number):
        return self.scopes.get(number, self)

    def status(self):
        return (
            "verified" if self.verified else ("loaded" if self.data else "not_loaded")
        )

    def archive(self):
        with self.load_lock:
            if self.data is None:
                self.data = verify_data(self.load(), self.spec)
            return self.data

    def detail(self, number):
        if number in self.scopes:
            return self.scopes[number].detail(number)
        entry = self.entries[number]
        before = self.status()
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            unpack(root, self.archive(), self.spec)
            text = (
                root / "src" / (entry["module"].replace(".", "/") + ".ac")
            ).read_text()
        return {
            **entry,
            "source": text,
            "sha256": self.spec["sha256"],
            "cache_before": before,
            "cache": self.status(),
            "prerequisites_checked": self.verified,
        }

    def replay(self, root, entry=None):
        n = entry["checks"] if entry else self.spec["checks"]
        modules = 1 if entry else self.spec["implementations"]
        # A target inside a package also verifies all its sibling implementations.
        # Count the actual signed package inventory before matching the checker report.
        if entry:
            directory = root / "src"
            for segment in entry["module"].split(".")[:-1]:
                directory = directory / segment
                if (directory / "interface.ac").is_file():
                    stores = list(directory.rglob("certs/*.jsonl"))
                    modules = len(stores)
                    n = 0
                    for store in stores:
                        with store.open("rb") as inp:
                            n += sum(1 for _ in inp)
                    break
        target = [entry["module"]] if entry else []
        _run(
            self.checker,
            root,
            ["check", *target, "--strict", "--jobs", "2"],
            {
                f"{n}/{n} OK",
                f"{n} certificates cached",
                "0 searches performed",
                f"rebuilt modules: {modules}",
            },
            timeout=120 if modules == 1 else 660,
        )
        return n

    def check(self, number=None, *, prove=False):
        if number in self.scopes:
            return self.scopes[number].check(number, prove=prove)
        entry = self.entries[number] if number is not None else None
        if prove and (not entry or not entry["fresh_search"]):
            raise ProofError("Only replay is supported for this entry.")
        start = time.monotonic()
        with self.lock:
            if self.audit_worker:
                # Leave room for the independent, full-library checker. Its
                # result never seeds the numbered proof sessions.
                self.audit_worker.close()
            if self.shared:
                self.shared.validate()
            before = self.status()
            shared_checks = replayed = imports_reused = 0
            reused = bool(entry and self.verified)
            plan = self.repeat_plan if reused else None
            if not reused or (not prove and plan is not None):
                if not reused:
                    self.verified = False
                    self.repeat_plan = None
                with TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    unpack(root, self.archive(), self.spec)
                    if not reused and self.shared and entry:
                        plan = self.shared.plan(root, self.spec, entry)
                    if plan is not None:
                        replayed, imports_reused = self.shared.worker.check(root, plan)
                        if not reused:
                            shared_checks = self.spec["checks"] - replayed
                    else:
                        if self.shared:
                            self.shared.worker.close()
                        replayed = self.replay(root)
            result = dict(
                sha256=self.spec["sha256"],
                base_reused=reused or bool(shared_checks),
                reuse="project" if reused else ("shared" if shared_checks else "none"),
                shared_checks=shared_checks,
                imports_reused=imports_reused,
                cache_before=before,
                cache="verified",
                prerequisites_checked=True,
                checked=self.spec["checks"],
                searches=0,
                replayed_now=replayed,
            )
            if entry:
                n = entry["checks"]
                result.update(
                    number=number,
                    module=entry["module"],
                    module_checked=n,
                    goals=entry["goals"],
                )
                if self.shared and (prove or plan is None):
                    # Fresh search and standalone replay load a separate kernel.
                    # Retain verified identities but release the resident kernel
                    # before starting either memory-intensive child process.
                    self.shared.worker.close()
                if prove:
                    mod = entry["module"]
                    f = Path("src/top100/certs") / (mod.split(".")[-1] + ".jsonl")
                    with TemporaryDirectory() as tmp:
                        root = Path(tmp)
                        unpack(root, self.archive(), self.spec)
                        (root / f).unlink()
                        _run(
                            self.checker,
                            root,
                            [
                                "verify",
                                mod,
                                "--force-search",
                                "--save-results",
                                "--jobs",
                                "1",
                                "--timeout",
                                "1",
                                "--activations",
                                "2000",
                            ],
                            {
                                f"force-searching: {mod}",
                                "rebuilt modules: 1",
                                f"{n}/{n} OK",
                                f"{n} searches performed",
                                f"{n} certificates created",
                            },
                            timeout=210,
                        )
                        replacement = (root / f).read_bytes()
                    rows = [json.loads(line) for line in replacement.splitlines()]
                    if (
                        len(rows) != n
                        or rows[-1]["goal"] != entry["goals"][-1]
                        or not set(entry["goals"]) <= {r["goal"] for r in rows}
                    ):
                        raise ProofError("Unexpected proof generation.")
                    result.update(
                        searches=n,
                        certificates=rows,
                        base_sha256=self.spec["sha256"],
                    )
                if prove or (reused and plan is None):
                    with TemporaryDirectory() as tmp:
                        root = Path(tmp)
                        unpack(root, self.archive(), self.spec)
                        if prove:
                            (root / f).write_bytes(replacement)
                        result["replayed_now"] += self.replay(root, entry)
            # Commit only after the entire request succeeds. Evidence always
            # describes the signed original, never generated replacements.
            if self.shared:
                self.shared.publish(plan.identities if plan else frozenset())
                self.repeat_plan = plan.repeat() if plan else None
            self.verified = True
            result["elapsed_ms"] = round((time.monotonic() - start) * 1000, 1)
            return result
