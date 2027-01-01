"""Select a closed proof project from authenticated ZIP records before extraction."""

from bisect import bisect_right
from collections import OrderedDict
from hashlib import sha256
import io
import json
from zipfile import BadZipFile, ZipFile, ZipInfo, ZIP_DEFLATED

from cloud.catalog import assemble
from cloud.dependency_plan import closure, files_for, root_imports
from cloud.proof_library import Library, MAX_BYTES, MAX_EXPANDED, ProofError
from cloud.submission import InvalidSubmission


class _Detail:
    """A GET needs just one theorem record. No prerequisites or proof search."""

    def __init__(self, compact, number):
        self.extended = compact.extended
        self.theorems = compact.theorems
        target = self.theorems[number]
        path = "src/top100/" + target["module"] + ".ac"
        records = compact._read({path})
        self.detail = dict(
            target, sha256=compact.catalog()["sha256"], source=records[path].decode()
        )

    def theorem(self, number):
        if number != self.detail["number"]:
            raise KeyError(number)
        return self.detail


class Compact:
    """One immutable signed index. LiveCatalog serializes selection, not search."""

    def __init__(self, index, checker, fetch, *, shared=None):
        self.index = index
        self.checker = checker
        self.fetch = fetch
        self.plan = index["plan"]
        self.shared = shared
        self.extended = None
        self.theorems = {t["number"]: t for t in self.catalog()["theorems"]}
        self.full = None
        self.recent = OrderedDict()

    def catalog(self):
        return self.index["catalog"]

    def theorem(self, number):
        # Only used for a number absent from the compact index.
        raise KeyError(number)

    def prove(self, number):
        raise KeyError(number)

    def select(self, *, number=None, imports=None, metadata=False):
        if number is not None:
            if number not in self.theorems:
                return self
            if metadata:
                return _Detail(self, number)
            imports = {"top100." + self.theorems[number]["module"]}
        elif metadata:
            return self
        elif imports is None:
            if self.full is None:
                data = assemble(self.index, self.fetch(None))
                self.full = Library(data, self.checker, self.catalog())
                self.full.extended = self.extended
            return self.full
        elif not imports <= self.plan.keys():
            raise InvalidSubmission(
                "Only modules in the current library may be imported."
            )

        modules = closure(self.plan, imports)
        if modules in self.recent:
            self.recent.move_to_end(modules)
            return self.recent[modules]
        names = files_for(modules, self.plan)
        try:
            records = self._read(names)
            project = self._project(records, modules)
        except (BadZipFile, KeyError, ValueError, IndexError, TypeError) as exc:
            raise ProofError("Invalid dependency archive.") from exc
        project.extended = self.extended
        self.recent[modules] = project
        # A verified scope can be dropped and rechecked. Never let arbitrary
        # combinations of user imports accumulate an unbounded cache.
        while sum(len(p.archive()) for p in self.recent.values()) > MAX_BYTES * 2:
            self.recent.popitem(last=False)
        return project

    def _read(self, names):
        try:
            return self._records(names)
        except (BadZipFile, KeyError, ValueError, IndexError, TypeError) as exc:
            raise ProofError("Invalid compact records.") from exc

    def _records(self, names):
        # The signed layout includes the ZIP directory. Its local record
        # offsets tell us exactly which Firestore documents to request.
        size = self.catalog()["bytes"]
        if not 0 < size <= MAX_BYTES:
            raise ProofError("Invalid compact project size.")
        spans = []
        starts = []
        offsets = {}
        pos = 0
        for key, length in self.index["layout"]:
            if key not in self.index["parts"] or length <= 0 or pos + length > size:
                raise ProofError("Invalid compact part layout.")
            starts.append(pos)
            start = offsets.get(key, 0)
            spans.append((pos, key, start, length))
            offsets[key] = start + length
            pos += length
        if pos != size or offsets.keys() != self.index["parts"].keys():
            raise ProofError("Incomplete compact layout.")
        stream = io.BytesIO(bytes(size))

        def fill(keys):
            parts = self.fetch(keys)
            if any(len(parts[k]) != offsets[k] for k in keys):
                raise ProofError("Incorrect compact part length.")
            for pos, key, offset, length in spans:
                if key in keys:
                    stream.seek(pos)
                    stream.write(parts[key][offset : offset + length])

        fill({"layout"})
        with ZipFile(stream) as archive:
            entries = sorted(archive.infolist(), key=lambda e: e.header_offset)
            expected = files_for(self.plan, self.plan)
            if (
                len(entries) != len(expected)
                or set(archive.namelist()) != expected
                or sum(e.file_size for e in entries) > MAX_EXPANDED
                or any(e.external_attr >> 28 != 8 for e in entries)
            ):
                raise ProofError("Unexpected compact file inventory.")
            ends = [e.header_offset for e in entries[1:]] + [archive.start_dir]
            needed = set()
            for entry, end in zip(entries, ends):
                start = entry.header_offset
                if not 0 <= start < end <= size:
                    raise ProofError("Invalid compact record offset.")
                if entry.filename in names:
                    i = bisect_right(starts, start) - 1
                    while i < len(spans) and starts[i] < end:
                        needed.add(spans[i][1])
                        i += 1
            if needed - {"layout"}:
                fill(needed - {"layout"})
            return {name: archive.read(name) for name in sorted(names)}

    def _project(self, records, modules):
        # The root manifest can contain stale hints from incremental builds.
        # It never decides which proofs to include. Package manifests must
        # travel intact with every member of the package.
        path = "src/certs/manifest.json"
        manifest = json.loads(records[path])
        manifest["implementation"] = {
            k: h for k, h in manifest["implementation"].items() if "src/" + k in records
        }
        required = root_imports(self.plan, modules, self.index["imports"])
        manifest["dependencies"] = {
            key: json.loads(
                records["src/" + key.replace(".", "/") + "/certs/manifest.json"]
            )["interface"]
            for key in required
        }
        records[path] = json.dumps(manifest, sort_keys=True).encode()
        out = io.BytesIO()
        counts = []
        with ZipFile(out, "w", compression=ZIP_DEFLATED) as archive:
            for name, data in records.items():
                if name.endswith(".jsonl"):
                    counts.append(len(data.splitlines()))
                entry = ZipInfo(name)
                entry.external_attr = 0o100644 << 16
                archive.writestr(entry, data, compress_type=ZIP_DEFLATED)
        data = out.getvalue()
        catalog = dict(
            format=self.catalog()["format"],
            bytes=len(data),
            sha256=sha256(data).hexdigest(),
            implementations=len(counts),
            checks=sum(counts),
            theorems=[
                t for t in self.theorems.values() if "top100." + t["module"] in modules
            ],
        )
        lib = Library(
            data, self.checker, catalog, selected_modules=modules, shared=self.shared
        )
        # The response identifies the signed source catalog, never the
        # incidental bytes of a temporary, locally packed projection.
        lib.digest = self.catalog()["sha256"]
        lib.catalog_checks = self.catalog()["checks"]
        return lib
