"""Stage the private runtime, pinned checker and Rust replay helper sources."""

import argparse
from hashlib import sha256
from pathlib import Path
import shutil
import tomllib


def stage_replay(root, out):
    project = Path("crates/project")
    for file in (Path("Cargo.toml"), Path("Cargo.lock"), project / "Cargo.toml"):
        (out / file).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / file, out / file)

    # Cargo resolves the entire workspace, including each explicitly declared
    # root binary, even when compiling only venticorn-project. No root code runs.
    stubs = out / "src/bin"
    stubs.mkdir(parents=True)
    for target in tomllib.loads((out / "Cargo.toml").read_text())["bin"]:
        name = target["name"]
        if not name.replace("-", "_").isidentifier():
            raise ValueError("Unexpected root binary name")
        (stubs / (name + ".rs")).touch()

    src = project / "src"
    for source in (root / src).rglob("*.rs"):
        rel = source.relative_to(root / src)
        if (
            "tests" in rel.parts
            or any(part.startswith(".") for part in rel.parts)
            or rel.name in {"tests.rs", "ort_utils.rs", "scoring_model.rs"}
            or ("bin" in rel.parts and rel.as_posix() != "bin/venticorn-replay.rs")
        ):
            continue
        if not source.is_file() or source.is_symlink():
            raise ValueError(f"Invalid Rust source: {rel}")
        dest = out / src / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, dest)


def prepare(binary, out):
    here = Path(__file__).resolve().parent
    dockerfile = (here / "Dockerfile").read_text()
    if (
        f"{sha256(binary.read_bytes()).hexdigest()}  /usr/local/bin/venticorn"
        not in dockerfile
    ):
        raise ValueError("Expected the VentiCorn v0.3.0 Linux x64 release binary")
    root = here.parent
    if not (root / "crates/project/src/bin/venticorn-replay.rs").is_file():
        raise ValueError("Missing venticorn-replay binary source")
    out.mkdir()
    stage_replay(root, out)
    for name in (
        "Dockerfile",
        "requirements.txt",
        "server.py",
        "submission.py",
        "proof_library.py",
        "catalog.py",
        "extended.py",
        "reuse.py",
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
