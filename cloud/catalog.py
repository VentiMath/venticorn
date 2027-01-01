"""One signed catalog. Group ZIP entries without recompressing proof data."""

from hashlib import sha256
import io
import json
import os
import re
from threading import Lock
from zipfile import ZipFile

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey

from cloud.extended import Extended
from cloud.proof_library import Library, MAX_BYTES, ProofError, client, validate


DOCUMENT = "proofCatalog/live"
PART_LIMIT = 900 * 1024
MAX_SHARED = (MAX_BYTES + PART_LIMIT - 1) // PART_LIMIT
SHARED = ("shared",) + tuple(f"shared{i}" for i in range(1, MAX_SHARED))
DOMAIN = b"venticorn/proofCatalog/live\0"
READ = {"timeout": 10, "retry": None}


def encode(index):
    return json.dumps(index, separators=(",", ":"), sort_keys=True).encode()


def _support_groups(plan, catalog):
    """Keep each dependency with exactly the files used by the same theorems."""
    from cloud.dependency_plan import closure, files_for

    targets = {"top100." + t["module"]: t["number"] for t in catalog["theorems"]}
    consumers = {name: [] for name in plan}
    for root, number in sorted(targets.items()):
        for name in closure(plan, [root]):
            consumers[name].append(number)
    groups = {}
    for name, numbers in sorted(consumers.items()):
        if name not in targets:
            groups.setdefault(tuple(numbers), []).append(name)

    # Hash membership, not consumer numbers. Adding a new theorem that uses
    # a whole existing group then leaves its name and stored bytes intact.
    fixed = files_for([], plan)
    paths = {name: "layout" for name in fixed}
    for members in groups.values():
        group = "g" + sha256(encode(members)).hexdigest()[:20]
        for path in files_for(members, plan) - fixed:
            paths[path] = group
    return paths


def split(data, catalog, plan=None):
    """Keep the ZIP directory and root manifest separate from stable files.

    Preserve the exact local records. Re-deflating on another OS can change the
    digest. Each theorem's source and certificates share one Firestore read.
    """
    parts = {}
    layout = []
    if len(data) > MAX_BYTES:
        raise ProofError("Catalog archive exceeds the size limit.")
    groups = _support_groups(plan, catalog) if plan is not None else None
    sizes = {}

    def append(group, record):
        out = parts.setdefault(group, bytearray())
        out.extend(record)
        if len(out) > PART_LIMIT:
            raise ProofError(f"Catalog part {group} exceeds the size limit.")
        if layout and layout[-1][0] == group:
            layout[-1][1] += len(record)
        else:
            layout.append([group, len(record)])

    def append_shared(group, start, end):
        # Group by module use, preserving legacy "shared" paging for old
        # indexes. Page boundaries can cut through individual ZIP records.
        size = sizes.get(group, 0)
        while start < end:
            page, offset = divmod(size, PART_LIMIT)
            stop = min(end, start + PART_LIMIT - offset)
            if group == "shared":
                key = SHARED[page]
            else:
                key = group if not page else f"{group}_{page}"
            append(key, data[start:stop])
            size += stop - start
            start = stop
        sizes[group] = size

    with ZipFile(io.BytesIO(data)) as archive:
        entries = sorted(archive.infolist(), key=lambda e: e.header_offset)
        offsets = [e.header_offset for e in entries] + [archive.start_dir]
        if offsets[0] != 0:
            raise ProofError("Unexpected ZIP prefix.")
        for entry, start, end in zip(entries, offsets, offsets[1:]):
            path = entry.filename
            match = re.fullmatch(
                r"src/top100/(?:certs/)?theorem_([0-9]{3})_\w+\.(?:ac|jsonl)", path
            )
            if match:
                group = "t" + match[1]
            elif groups is None:
                group = "layout" if path == "src/certs/manifest.json" else "shared"
            else:
                group = groups.get(path)
                if group is None:
                    raise ProofError("File outside the dependency plan.")
            if group == "layout" or match:
                append(group, data[start:end])
            else:
                append_shared(group, start, end)
        append("layout", data[archive.start_dir :])
    blobs = {k: bytes(v) for k, v in parts.items()}
    index = {
        "catalog": catalog,
        "layout": layout,
        "parts": {k: sha256(v).hexdigest() for k, v in blobs.items()},
    }
    if plan is not None:
        index["plan"] = plan
    return index, blobs


def assemble(index, blobs):
    offsets = dict.fromkeys(blobs, 0)
    data = bytearray()
    for name, length in index["layout"]:
        start = offsets[name]
        end = start + length
        if length <= 0 or end > len(blobs[name]) or len(data) + length > MAX_BYTES:
            raise ProofError("Invalid library layout.")
        data.extend(blobs[name][start:end])
        offsets[name] = end
    if any(offsets[k] != len(v) for k, v in blobs.items()):
        raise ProofError("Unexpected part data.")
    return validate(bytes(data), index["catalog"])


def read_index(snapshot, public_key):
    if not snapshot.exists:
        raise ProofError("Missing live catalog.")
    fields = snapshot.to_dict()
    payload, signature = fields.get("index"), fields.get("signature")
    if not isinstance(payload, bytes) or not isinstance(signature, bytes):
        raise ProofError("Unsigned catalog.")
    try:
        public_key.verify(signature, DOMAIN + payload)
    except InvalidSignature as exc:
        raise ProofError("Untrusted catalog.") from exc
    return json.loads(payload)


def _parts(index):
    parts = index.get("parts")
    planned = "plan" in index
    if (
        not isinstance(parts, dict)
        or not parts
        or (not planned and len(parts) > 101 + MAX_SHARED)
    ):
        raise ProofError("Invalid catalog parts.")
    for k, h in parts.items():
        if (
            not isinstance(k, str)
            or not isinstance(h, str)
            or not re.fullmatch("[0-9a-f]{64}", h)
            or not (
                re.fullmatch("layout|t[0-9]{3}", k)
                or (not planned and k in SHARED)
                or (planned and re.fullmatch(r"g[0-9a-f]{20}(?:_[1-9][0-9]*)?", k))
            )
        ):
            raise ProofError("Invalid catalog parts.")
    return parts


def read_parts(ref, db, index, cache, *, selected=None):
    # BatchGet may return documents in any order. Only reuse the bytes whose
    # hashes match this request's authenticated index.
    parts = _parts(index)
    wanted = parts.keys() if selected is None else set(selected)
    if not wanted <= parts.keys():
        raise ProofError("Unknown catalog part.")
    result = {k: cache[h] for k, h in parts.items() if k in wanted and h in cache}
    missing = [
        ref.collection("parts").document(k)
        for k in parts
        if k in wanted and k not in result
    ]
    if missing:
        for snapshot in db.get_all(missing, **READ):
            data = snapshot.get("data") if snapshot.exists else None
            if (
                snapshot.id not in wanted
                or snapshot.id in result
                or not isinstance(data, bytes)
                or len(data) > PART_LIMIT
                or sha256(data).hexdigest() != parts.get(snapshot.id)
            ):
                raise ProofError("Catalog part failed verification.")
            result[snapshot.id] = data
    if result.keys() != wanted:
        raise ProofError("Missing catalog part.")
    return result


class LiveCatalog:
    """Read once per request. Never mutate a library used by an in-flight proof."""

    def __init__(self, db, checker, public_key):
        self.db = db
        self.ref = db.document(DOCUMENT)
        self.checker = checker
        self.key = public_key
        self._cache = {}
        self._index = None
        self._library = None
        self._lock = Lock()

    @classmethod
    def from_env(cls):
        return cls(
            client(os.environ["VENTICORN_PROJECT"]),
            os.environ.get("VENTICORN_CHECKER", "/usr/local/bin/venticorn"),
            Ed25519PublicKey.from_public_bytes(
                bytes.fromhex(os.environ["VENTICORN_CATALOG_KEY"])
            ),
        )

    def _open(self, index, cache):
        # Each view retains its own hash cache so an older request can't
        # populate the cache of a newer catalog while finishing its proof.
        ref, db = self.ref, self.db

        def fetch(group_names):
            parts = read_parts(ref, db, index, cache, selected=group_names)
            cache.update({index["parts"][k]: data for k, data in parts.items()})
            return parts

        if "plan" in index:
            from cloud.compact import Compact
            from cloud.reuse import SharedProofs

            helper = os.environ.get("VENTICORN_REPLAY")
            shared = SharedProofs(self.checker, helper) if helper else None
            library = Compact(index, self.checker, fetch, shared=shared)
        else:
            data = assemble(index, fetch(None))
            library = Library(data, self.checker, index["catalog"])
        if "extended" in index:
            library.extended = Extended.from_catalog(
                db, ref, index["extended"], library.checker
            )
        else:
            library.extended = None
        return library

    def current(self, *, number=None, imports=None, metadata=False):
        with self._lock:
            snapshot = self.ref.get(**READ)
            for attempt in range(2):
                index = read_index(snapshot, self.key)
                try:
                    if index == self._index:
                        library, cache = self._library, self._cache
                    else:
                        hashes = set(_parts(index).values())
                        cache = {
                            h: data for h, data in self._cache.items() if h in hashes
                        }
                        library = self._open(index, cache)
                    if "plan" in index:
                        result = library.select(
                            number=number, imports=imports, metadata=metadata
                        )
                    else:
                        result = library
                except ProofError:
                    # A commit between Get and BatchGet can replace a part.
                    if attempt:
                        raise
                    newer = self.ref.get(**READ)
                    if newer.update_time == snapshot.update_time:
                        raise
                    snapshot = newer
                    continue
                self._cache, self._index, self._library = cache, index, library
                return result
