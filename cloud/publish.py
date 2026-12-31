"""Verify and atomically extend the live catalog. Never run inside the service."""

import argparse
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import re
import subprocess
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

from cloud.catalog import (
    DOCUMENT,
    DOMAIN,
    READ,
    LiveCatalog,
    assemble,
    encode,
    read_index,
    read_parts,
    split,
)
from cloud.proof_library import (
    Library,
    MAX_BYTES,
    MAX_EXPANDED,
    MAX_FILES,
    ProofError,
    client,
)
from cloud.submission import TOKEN


def package(root):
    """Build a deterministic ZIP. Exclude nothing silently from a proof project."""
    out = io.BytesIO()
    size = 0
    with ZipFile(out, "w") as archive:
        for path in sorted(root.rglob("*")):
            if path.is_symlink():
                raise ProofError("Symlinks are not allowed.")
            if path.is_dir():
                continue
            size += path.stat().st_size
            if not path.is_file() or size > MAX_EXPANDED:
                raise ProofError("Invalid project file or size.")
            # Use the same fixed timestamp as the original library export.
            entry = ZipInfo(path.relative_to(root).as_posix(), (2026, 12, 31, 0, 0, 0))
            entry.external_attr = 0o100644 << 16
            archive.writestr(
                entry, path.read_bytes(), compress_type=ZIP_DEFLATED, compresslevel=9
            )
    return out.getvalue()


def describe(data, names):
    if not 0 < len(data) <= MAX_BYTES:
        raise ProofError("Invalid archive size.")
    targets = []
    checks = implementations = 0
    with ZipFile(io.BytesIO(data)) as archive:
        if len(archive.infolist()) > MAX_FILES:
            raise ProofError("Too many project files.")
        if sum(f.file_size for f in archive.infolist()) > MAX_EXPANDED:
            raise ProofError("Project too large.")
        for path in archive.namelist():
            if path in (
                "src/submission.ac",
                "src/certs/submission.jsonl",
            ) or path.startswith("src/submission/"):
                raise ProofError("The submission module is reserved.")
            if path.endswith(".ac"):
                code = archive.read(path).decode()
                if "axiom" in TOKEN.findall(re.sub(r"//.*", "", code)):
                    raise ProofError("Explicit axioms are not accepted.")
            if not path.endswith(".jsonl"):
                continue
            implementations += 1
            count = len(archive.read(path).splitlines())
            checks += count
            target = re.fullmatch(
                r"src/top100/certs/(theorem_([0-9]{3})_[a-z0-9_]+)\.jsonl", path
            )
            if target:
                number = int(target[2])
                name = names.get(number)
                if not isinstance(name, str) or not 0 < len(name.strip()) <= 160:
                    raise ProofError(f"A title is required for theorem {number}.")
                targets.append(
                    dict(number=number, name=name, module=target[1], checks=count)
                )
    if not targets or set(names) != {t["number"] for t in targets}:
        raise ProofError("The theorem list does not match the project.")
    return dict(
        sha256=sha256(data).hexdigest(),
        bytes=len(data),
        format=27,
        checks=checks,
        implementations=implementations,
        theorems=sorted(targets, key=lambda t: t["number"]),
    )


def ensure_extension(old, data):
    with ZipFile(io.BytesIO(old)) as before, ZipFile(io.BytesIO(data)) as after:
        for path in before.namelist():
            if path.endswith("/certs/manifest.json"):
                continue
            if path not in after.namelist() or before.read(path) != after.read(path):
                raise ProofError(f"Existing project file changed or missing: {path}")


def commit(db, snapshot, key, previous, index, blobs):
    ref = db.document(DOCUMENT)
    payload = encode(index)
    signed = {"index": payload, "signature": key.sign(DOMAIN + payload)}
    batch = db.batch()
    if previous is None:
        batch.create(ref, signed)
    else:
        batch.update(
            ref, signed, option=db.write_option(last_update_time=snapshot.update_time)
        )
    changed = []
    for group, digest in index["parts"].items():
        if previous and previous["parts"].get(group) == digest:
            continue
        changed.append(group)
        batch.set(ref.collection("parts").document(group), {"data": blobs[group]})
    # Firestore rejects the whole write if another publisher won the race.
    batch.commit(**READ)
    return sorted(changed)


def publish(db, checker, path, key, titles=None, *, initialize=None):
    ref = db.document(DOCUMENT)
    snapshot = ref.get(**READ)
    public = key.public_key()
    previous = read_index(snapshot, public) if snapshot.exists else None
    if previous:
        current = previous["catalog"]
        parts = read_parts(ref, db, previous, {})
        old = assemble(previous, parts)
    elif initialize is not None:
        current = initialize
    else:
        raise ProofError("Use an approved catalog to initialize the project.")
    names = {t["number"]: t["name"] for t in current["theorems"]}
    for number, title in (titles or {}).items():
        if number in names and names[number] != title:
            raise ProofError("An existing title cannot be replaced.")
        names[number] = title

    if path.is_dir():
        data = package(path)
    else:
        with path.open("rb") as source:
            data = source.read(MAX_BYTES + 1)
    catalog = describe(data, names)
    if initialize is not None and initialize != catalog:
        raise ProofError("Bootstrap archive differs from the approved catalog.")
    if previous:
        ensure_extension(old, data)
    library = Library(data, checker, catalog)
    library.check()
    index, blobs = split(data, catalog)
    if assemble(index, blobs) != data:
        raise ProofError("Library round trip failed.")
    changed = []
    if previous != index:
        if previous:
            added = library.theorems.keys() - {t["number"] for t in current["theorems"]}
            if not added:
                raise ProofError("An extension must add a theorem.")
            for n in sorted(added):
                library.prove(n)
        changed = commit(db, snapshot, key, previous, index, blobs)
    stored = LiveCatalog(db, checker, public).current()
    if stored.catalog() != catalog or stored.archive() != data:
        raise ProofError("The catalog changed before read-back.")
    return {
        **stored.check(),
        "index_bytes_written": len(encode(index)) + 64 if changed else 0,
        "project": db.project,
        "document": DOCUMENT,
        "theorems": len(stored.theorems),
        "bytes": len(data),
        "parts_written": changed,
        "payload_bytes_written": sum(len(blobs[k]) for k in changed),
        "writes": len(changed) + int(bool(changed)),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", required=True)
    parser.add_argument("--checker", required=True)
    parser.add_argument(
        "--gcloud-account",
        help="Use this signed-in gcloud account instead of application default credentials",
    )
    parser.add_argument("--key", type=Path, required=True)
    parser.add_argument(
        "--initialize", type=Path, help="Approved catalog for first publication only"
    )
    parser.add_argument("--name", action="append", default=[], metavar="NUMBER=TITLE")
    parser.add_argument(
        "project_path", type=Path, help="Clean Acorn project directory or ZIP"
    )
    args = parser.parse_args()
    if args.key.stat().st_mode & 0o077:
        parser.error("The signing key must be private to its owner.")
    if args.project_path.is_dir() and args.key.resolve().is_relative_to(
        args.project_path.resolve()
    ):
        parser.error("Keep the signing key outside the project.")
    if args.project != "demo-venticorn" and os.getenv("FIRESTORE_EMULATOR_HOST"):
        parser.error("Unset the Firestore emulator for a cloud project.")
    names = {}
    for entry in args.name:
        number, sep, title = entry.partition("=")
        if not (sep and number.isdecimal()) or int(number) in names:
            parser.error("Use a unique --name NUMBER=TITLE for each new theorem.")
        names[int(number)] = title
    key = Ed25519PrivateKey.from_private_bytes(args.key.read_bytes())
    approved = json.loads(args.initialize.read_text()) if args.initialize else None
    credentials = None
    if args.gcloud_account:
        if args.project not in ("ventimath", "ventimath-staging"):
            parser.error("Only use gcloud with a VentiMath cloud project.")
        from google.oauth2.credentials import Credentials

        token = subprocess.check_output(
            [
                "gcloud",
                "auth",
                "print-access-token",
                "--account=" + args.gcloud_account,
                "--project=" + args.project,
            ],
            text=True,
            timeout=20,
        ).strip()
        credentials = Credentials(token)
    receipt = publish(
        client(args.project, credentials),
        args.checker,
        args.project_path,
        key,
        names,
        initialize=approved,
    )
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
