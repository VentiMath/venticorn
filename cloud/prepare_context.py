"""Stage the two cloud executables from one checkout, without local proof data."""

import argparse
from pathlib import Path
import shutil


def prepare(out):
    root = Path(__file__).resolve().parent.parent
    out.mkdir()
    paths = [
        "Cargo.toml",
        "Cargo.lock",
        "build.rs",
        "crates/project/Cargo.toml",
        "files/models/model-2024-09-25-15-33-10.onnx",
        "files/models/model-20260705-consistent-h128-l3.onnx",
        "files/models/model-20260705-consistent-h128-l3.features.json",
        "vscode/extension/acornlib/LICENSE",
        "vscode/extension/acornlib/NOTICE",
    ]
    # build.rs embeds the small editor starter library and fingerprints the
    # root sources. The service reads the live proof catalog from Firestore.
    paths.extend(
        str(p.relative_to(root))
        for p in (root / "vscode/extension/acornlib").glob("*.ac")
    )
    for subdir in ("src", "crates/project/src"):
        paths.extend(
            str(p.relative_to(root))
            for p in (root / subdir).rglob("*.rs")
            if "tests" not in p.relative_to(root).parts and p.name != "tests.rs"
        )
    for name in paths:
        source = root / name
        if source.is_symlink() or not source.is_file() or source.resolve() != source:
            raise ValueError(f"Invalid build input: {name}")
        dest = out / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, dest)
    for name in (
        "Dockerfile",
        "requirements.txt",
        "server.py",
        "submission.py",
        "proof_library.py",
        "catalog.py",
        "compact.py",
        "dependency_plan.py",
        "extended.py",
        "reuse.py",
        "__init__.py",
    ):
        shutil.copyfile(root / "cloud" / name, out / name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="New directory outside the checkout")
    prepare(parser.parse_args().directory)
