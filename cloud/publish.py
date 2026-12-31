"""Publish the pinned proof library once. No overwrite, delete, or collection scans."""

import argparse
import json
from pathlib import Path

from google.api_core.exceptions import AlreadyExists

from cloud.proof_library import (
    COLLECTION,
    Library,
    MAX_BYTES,
    PIN,
    ProofError,
    client,
    validate,
)


def publish(db, checker, path):
    with path.open("rb") as fh:
        data = validate(fh.read(MAX_BYTES + 1))
    Library(lambda: data, checker).check()
    ref = db.collection(COLLECTION).document(Library.digest)
    document = {**PIN, "bundle": data}
    created = True
    try:
        ref.create(document, retry=None, timeout=10)
    except AlreadyExists:
        created = False
    snapshot = ref.get(retry=None, timeout=10)
    if not snapshot.exists or snapshot.to_dict() != document:
        raise ProofError("Stored library differs from the verified project.")
    receipt = Library(lambda: snapshot.to_dict()["bundle"], checker).check()
    return {
        **receipt,
        "created": created,
        "project": db.project,
        "document": ref.path,
        "bytes": len(data),
        "read_time": snapshot.read_time.isoformat(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", required=True)
    parser.add_argument("--checker", required=True)
    parser.add_argument("path", type=Path)
    args = parser.parse_args()
    print(json.dumps(publish(client(args.project), args.checker, args.path), indent=2))


if __name__ == "__main__":
    main()
