"""Verify and atomically extend the live catalog. Never run inside the service."""

import argparse
from hashlib import sha256
import io
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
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
from cloud.compact import Compact
from cloud.proof_library import (
    Library,
    MAX_BYTES,
    MAX_FILE_BYTES,
    ProofError,
    check_expansion,
    client,
)
from cloud.dependency_plan import build_plan
from cloud.foundation_catalog import from_export, resolve_foundations
from cloud.shortening import removed_steps
from cloud.submission import TOKEN


def package(root):
    """Build a deterministic ZIP. Exclude nothing silently from a proof project."""
    out = io.BytesIO()
    with ZipFile(out, "w") as archive:
        for path in sorted(root.rglob("*")):
            if path.is_symlink():
                raise ProofError("Symlinks are not allowed.")
            if path.is_dir():
                continue
            if not path.is_file() or path.stat().st_size > MAX_FILE_BYTES:
                raise ProofError("Invalid project file or size.")
            # Use the same fixed timestamp as the original library export.
            entry = ZipInfo(path.relative_to(root).as_posix(), (2026, 12, 31, 0, 0, 0))
            entry.external_attr = 0o100644 << 16
            archive.writestr(
                entry, path.read_bytes(), compress_type=ZIP_DEFLATED, compresslevel=9
            )
            if out.tell() > MAX_BYTES:
                raise ProofError("Invalid archive size.")
        check_expansion(archive)
    if out.tell() > MAX_BYTES:
        raise ProofError("Invalid archive size.")
    return out.getvalue()


def describe(data, names):
    if not 0 < len(data) <= MAX_BYTES:
        raise ProofError("Invalid archive size.")
    targets = []
    checks = implementations = 0
    with ZipFile(io.BytesIO(data)) as archive:
        check_expansion(archive)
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


def ensure_extension(old, data, *, shorten=False):
    removed = 0
    with ZipFile(io.BytesIO(old)) as before, ZipFile(io.BytesIO(data)) as after:
        for path in before.namelist():
            if path.endswith("/certs/manifest.json"):
                continue
            if path in after.namelist():
                original, updated = before.read(path), after.read(path)
                if original == updated:
                    continue
                if shorten and path.endswith(".jsonl"):
                    removed += removed_steps(original, updated)
                    continue
            raise ProofError(f"Existing project file changed or missing: {path}")
    return removed


def _new_entries(previous, index):
    before = (previous or {}).get("catalog", {}).get("foundations", {})
    after = index["catalog"].get("foundations", {})
    if any(after.get(k) != v for k, v in before.items()):
        raise ProofError("An existing foundation cannot be replaced.")
    return {k: v for k, v in after.items() if k not in before}


def _retired(previous, index):
    return sorted((previous or {}).get("parts", {}).keys() - index["parts"].keys())


def _check_entries(ref, db, entries):
    if not entries:
        return
    docs = [ref.collection("foundations").document(slug) for slug in entries]
    stored = {s.id: s.to_dict() for s in db.get_all(docs, **READ)}
    if stored != entries:
        raise ProofError("Foundation read-back differs from the signed catalog.")


def commit(db, snapshot, key, previous, index, blobs):
    ref = db.document(DOCUMENT)
    payload = encode(index)
    if len(payload) > 900 * 1024:
        raise ProofError("Signed index exceeds the publisher limit.")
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
    for slug, entry in _new_entries(previous, index).items():
        batch.create(ref.collection("foundations").document(slug), entry)
    for group in _retired(previous, index):
        batch.delete(ref.collection("parts").document(group))
    # Firestore rejects the whole write if another publisher won the race.
    batch.commit(**READ)
    return sorted(changed)


def publish(
    db,
    checker,
    path,
    key,
    titles=None,
    *,
    initialize=None,
    foundations=None,
    shorten=False,
):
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
    # The signed catalog is authoritative. The additional documents are
    # projections for browsing a single entry without reading proof data.
    entries = dict(current.get("foundations", {})) if previous else {}
    proposed = {}
    if not previous and foundations is None and current.get("foundations"):
        foundations = from_export(current["foundations"])
    if foundations is not None:
        proposed = resolve_foundations(data, names, foundations)
        entries.update(proposed)
    if entries:
        catalog["foundations"] = entries
    if initialize is not None and encode(initialize) != encode(catalog):
        raise ProofError("Bootstrap archive differs from the approved catalog.")
    removed = ensure_extension(old, data, shorten=shorten) if previous else 0
    library = Library(data, checker, catalog)
    library.check()
    with TemporaryDirectory() as work:
        library.unpack(Path(work))
        source_edges = {}
        plan = build_plan(Path(work), checker, source_edges=source_edges)
    index, blobs = split(data, catalog, plan=plan)
    index["imports"] = source_edges
    if previous and "extended" in previous:
        index["extended"] = previous["extended"]
    if assemble(index, blobs) != data:
        raise ProofError("Library round trip failed.")
    changed = []
    new_entries = _new_entries(previous, index)
    retired = _retired(previous, index)
    if previous != index:
        if previous:
            added = library.theorems.keys() - {t["number"] for t in current["theorems"]}
            if not added and not new_entries:
                upgrading = (
                    "plan" not in previous and old == data and current == catalog
                )
                if not removed and not upgrading:
                    raise ProofError("Publish an addition or shorten saved proofs.")
                with ZipFile(io.BytesIO(old)) as a, ZipFile(io.BytesIO(data)) as b:
                    if set(a.namelist()) != set(b.namelist()):
                        raise ProofError(
                            "A certificate-only update cannot change the file inventory."
                        )
            # Exercise the same dependency selection as a live request before
            # committing. A full replay alone could mask a missing import.
            compact = Compact(index, checker, lambda keys: {k: blobs[k] for k in keys})
            for n in sorted(added):
                compact.select(number=n).prove(n)
        changed = commit(db, snapshot, key, previous, index, blobs)
    stored = LiveCatalog(db, checker, public).current()
    if stored.catalog() != catalog or stored.archive() != data:
        raise ProofError("The catalog changed before read-back.")
    _check_entries(ref, db, proposed)
    return {
        **stored.check(),
        "foundations": len(entries),
        "foundations_written": len(new_entries),
        "steps_removed": removed,
        "parts_retired": retired,
        "index_bytes_written": len(encode(index)) + 64 if previous != index else 0,
        "project": db.project,
        "document": DOCUMENT,
        "theorems": len(stored.theorems),
        "bytes": len(data),
        "parts_written": changed,
        "payload_bytes_written": sum(len(blobs[k]) for k in changed),
        "writes": len(changed)
        + len(new_entries)
        + len(retired)
        + int(previous != index),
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
    parser.add_argument(
        "--foundations", type=Path, help="Reviewed foundation entries in JSON"
    )
    parser.add_argument(
        "--shorten",
        action="store_true",
        help="Permit replay-verified step deletions in existing proofs",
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
        foundations=(
            json.loads(args.foundations.read_text()) if args.foundations else None
        ),
        shorten=args.shorten,
    )
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
