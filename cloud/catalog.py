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


def split(data, catalog):
    """Keep the ZIP directory and root manifest separate from stable files.

    Preserve the exact local records. Re-deflating on another OS can change the
    digest. Each theorem's source and certificates share one Firestore read.
    """
    parts = {}
    layout = []
    shared_size = 0
    if len(data) > MAX_BYTES:
        raise ProofError("Catalog archive exceeds the size limit.")

    def append(group, record):
        out = parts.setdefault(group, bytearray())
        out.extend(record)
        if len(out) > PART_LIMIT:
            raise ProofError(f"Catalog part {group} exceeds the size limit.")
        if layout and layout[-1][0] == group:
            layout[-1][1] += len(record)
        else:
            layout.append([group, len(record)])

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
            elif path == "src/certs/manifest.json":
                group = "layout"
            else:
                # Split the stream of prerequisite bytes, even when a single
                # ZIP record crosses a document boundary. The signed layout
                # restores the original interleaving with theorem records.
                while start < end:
                    page, offset = divmod(shared_size, PART_LIMIT)
                    stop = min(end, start + PART_LIMIT - offset)
                    append(SHARED[page], data[start:stop])
                    shared_size += stop - start
                    start = stop
                continue
            append(group, data[start:end])
        append("layout", data[archive.start_dir :])
    blobs = {k: bytes(v) for k, v in parts.items()}
    return {
        "catalog": catalog,
        "layout": layout,
        "parts": {k: sha256(v).hexdigest() for k, v in blobs.items()},
    }, blobs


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


def read_parts(ref, db, index, cache):
    # BatchGet may return documents in any order. Only reuse the bytes whose
    # hashes match this request's authenticated index.
    parts = index["parts"]
    if not 0 < len(parts) <= 101 + MAX_SHARED or any(
        k not in SHARED and not re.fullmatch("layout|t[0-9]{3}", k) for k in parts
    ):
        raise ProofError("Invalid catalog parts.")
    result = {k: cache[h] for k, h in parts.items() if h in cache}
    missing = [ref.collection("parts").document(k) for k in parts if k not in result]
    if missing:
        for snapshot in db.get_all(missing, **READ):
            data = snapshot.get("data") if snapshot.exists else None
            if (
                not isinstance(data, bytes)
                or len(data) > PART_LIMIT
                or sha256(data).hexdigest() != parts.get(snapshot.id)
            ):
                raise ProofError("Catalog part failed verification.")
            result[snapshot.id] = data
    if result.keys() != parts.keys():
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

    def current(self):
        with self._lock:
            snapshot = self.ref.get(**READ)
            for attempt in range(2):
                index = read_index(snapshot, self.key)
                if index == self._index:
                    return self._library
                try:
                    parts = read_parts(self.ref, self.db, index, self._cache)
                except ProofError:
                    # A commit between Get and BatchGet can replace a part.
                    if attempt:
                        raise
                    newer = self.ref.get(**READ)
                    if newer.update_time == snapshot.update_time:
                        raise
                    snapshot = newer
                    continue
                data = assemble(index, parts)
                library = Library(data, self.checker, index["catalog"])
                if "extended" in index:
                    library.extended = Extended.from_catalog(
                        self.db, self.ref, index["extended"], library.checker
                    )
                self._cache = {h: parts[k] for k, h in index["parts"].items()}
                self._index, self._library = index, library
                return library
