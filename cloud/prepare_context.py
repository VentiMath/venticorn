"""Stage only the runtime files and pinned Linux binary for Cloud Run."""

import argparse
from hashlib import sha256
from pathlib import Path
import shutil


def prepare(binary, out):
    here = Path(__file__).resolve().parent
    dockerfile = (here / "Dockerfile").read_text()
    if (
        f"{sha256(binary.read_bytes()).hexdigest()}  /usr/local/bin/venticorn"
        not in dockerfile
    ):
        raise ValueError("Expected the VentiCorn v0.3.0 Linux x64 release binary")
    out.mkdir()
    for name in (
        "Dockerfile",
        "requirements.txt",
        "server.py",
        "submission.py",
        "proof_library.py",
        "catalog.py",
        "extended.py",
        "__init__.py",
    ):
        shutil.copyfile(here / name, out / name)
    shutil.copyfile(binary, out / "venticorn-v0.3.0-linux-x64")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument(
        "directory", type=Path, help="New directory outside the checkout"
    )
    args = parser.parse_args()
    prepare(args.binary, args.directory)
