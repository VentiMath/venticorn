"""Firestore-backed, immutable proof library. Only a locally pinned ZIP can run."""

import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory, TemporaryFile
import threading
import time
import zipfile


PIN = json.loads(Path(__file__).with_name("library.json").read_text())
THEOREMS = {t["number"]: t for t in PIN["theorems"]}
MAX_BYTES = 900 * 1024
COLLECTION = "proofBundles"


class ProofError(Exception):
    """The stored project or a VentiCorn result failed validation."""


def validate(data):
    # The digest comes from the deployed code, never from the caller or database.
    if (
        not isinstance(data, bytes)
        or not 0 < len(data) == PIN["bytes"] <= MAX_BYTES
        or hashlib.sha256(data).hexdigest() != PIN["sha256"]
    ):
        raise ProofError("The archive does not match the pinned library.")
    return data


def client(project, credentials=None):
    from google.cloud import firestore

    host = os.getenv("FIRESTORE_EMULATOR_HOST")
    if host:
        if project != "demo-venticorn" or not re.fullmatch(
            r"127\.0\.0\.1:[0-9]{1,5}", host
        ):
            raise ValueError("Use demo-venticorn and a loopback Firestore emulator.")
    elif project not in ("ventimath", "ventimath-staging"):
        raise ValueError("An explicit VentiMath Firestore project is required.")
    return firestore.Client(
        project=project, database="(default)", credentials=credentials
    )


def _unpack(data, root):
    with zipfile.ZipFile(io.BytesIO(validate(data))) as z:
        paths = set()
        size = 0
        for entry in z.infolist():
            name = entry.filename
            size += entry.file_size
            if (
                size > 8 * 1024 * 1024
                or len(paths) >= 512
                or name in paths
                or entry.is_dir()
                or entry.external_attr >> 28 != 8
            ):
                raise ProofError("Invalid archive entry.")
            paths.add(name)
            if name not in ("LICENSE", "acorn.toml") and not re.fullmatch(
                r"src/(?:[a-z0-9_]+/)*(?:[a-z0-9_]+\.ac|certs/(?:manifest\.json|[a-z0-9_]+\.jsonl))",
                name,
            ):
                raise ProofError("Unexpected project path.")
            if "/certs/" in name and name.endswith(".ac"):
                raise ProofError("Unexpected certificate source.")
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as output:
                output.write(z.read(entry))
    config = (root / "acorn.toml").read_text()
    if config != f"project_format_version = {PIN['format']}\n":
        raise ProofError("Unsupported project settings.")
    sources = {
        x for x in paths if x.endswith(".ac") and not x.endswith("/interface.ac")
    }
    stores = {x for x in paths if x.endswith(".jsonl")}
    expected = {
        str(Path(x).parent / "certs" / (Path(x).stem + ".jsonl")) for x in sources
    }
    if len(sources) != PIN["implementations"] or stores != expected:
        raise ProofError("Certificate inventory mismatch.")
    if sum(len((root / x).read_bytes().splitlines()) for x in stores) != PIN["checks"]:
        raise ProofError("Certificate count mismatch.")
    for t in THEOREMS.values():
        module = t["module"]
        name = module.replace("theorem_", "top100_", 1)
        code = (root / "src/top100" / (module + ".ac")).read_text()
        rows = (
            (root / "src/top100/certs" / (module + ".jsonl")).read_text().splitlines()
        )
        if (
            len(rows) != t["checks"]
            or json.loads(rows[-1])["goal"] != name
            or not re.search(rf"^theorem {name}\b", code, re.M)
        ):
            raise ProofError("Top 100 target mismatch.")


class ProverTimeout(ProofError):
    """The whole process exceeded its wall-clock limit."""


# Apply per-file limits in the child only. Avoid preexec_fn in a threaded
# server. The launcher gets no source text, shell or caller-controlled flags.
_LIMITS = """
import os, resource, sys
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
resource.setrlimit(resource.RLIMIT_FSIZE, (1048576, 1048576))
os.execv(sys.argv[1], sys.argv[1:])
"""


def _execute(exe, root, args, timeout=30, *, submitted=False):
    command = [exe, *args, "--lib", str(root), "--timing"]
    if submitted:
        command = [sys.executable, "-I", "-S", "-c", _LIMITS, *command]
    try:
        with TemporaryFile(dir=root) as log:
            result = subprocess.run(
                command,
                cwd=root,
                stdin=subprocess.DEVNULL,
                stdout=log,
                stderr=subprocess.DEVNULL,
                timeout=timeout,
                env={"HOME": str(root), "PATH": os.defpath},
            )
            log.seek(0)
            result.stdout = log.read(1024 * 1024).decode("utf-8", errors="replace")
            return result
    except subprocess.TimeoutExpired as exc:
        raise ProverTimeout("VentiCorn timed out.") from exc


def _confirm(result, expected):
    lines = {s.strip() for s in result.stdout.splitlines()}
    if (
        result.returncode
        or any("certificates unused" in line for line in lines)
        or not (expected | {"Verification succeeded.", "skipped modules: 0"}) <= lines
    ):
        raise ProofError("VentiCorn did not confirm every requested obligation.")


def _run(exe, root, args, expected, *, submitted=False):
    _confirm(_execute(exe, root, args, submitted=submitted), expected)


class Library:
    digest = PIN["sha256"]

    def __init__(self, loader, checker):
        self._loader = loader
        self.checker = str(Path(checker).resolve(strict=True))
        self._lock = threading.Lock()
        self._data = None

    @classmethod
    def from_client(cls, db, checker):
        ref = db.collection(COLLECTION).document(cls.digest)

        def load():
            snapshot = ref.get(retry=None, timeout=10)
            if not snapshot.exists:
                raise ProofError("Missing proof library.")
            return snapshot.to_dict().get("bundle")

        return cls(load, checker)

    @classmethod
    def from_env(cls):
        return cls.from_client(
            client(os.environ["VENTICORN_PROJECT"]),
            os.environ.get("VENTICORN_CHECKER", "/usr/local/bin/venticorn"),
        )

    def archive(self):
        # A worker reads the single immutable document once. Never cache a failed read.
        with self._lock:
            if self._data is None:
                self._data = validate(self._loader())
            return self._data

    def catalog(self):
        return PIN

    def theorem(self, number):
        t = THEOREMS[number]
        with zipfile.ZipFile(io.BytesIO(self.archive())) as z:
            source = z.read("src/top100/" + t["module"] + ".ac").decode()
        return {**t, "sha256": self.digest, "source": source}

    def _replay(self, root, extra_checks=0):
        n = PIN["checks"] + extra_checks
        modules = PIN["implementations"] + int(extra_checks > 0)
        _run(
            self.checker,
            root,
            ["check", "--strict", "--jobs", "4"],
            {
                f"{n}/{n} OK",
                f"{n} certificates cached",
                "0 searches performed",
                f"rebuilt modules: {modules}",
            },
            submitted=extra_checks > 0,
        )

    def check(self):
        start = time.monotonic()
        with TemporaryDirectory() as work:
            root = Path(work)
            _unpack(self.archive(), root)
            self._replay(root)
        return {
            "sha256": self.digest,
            "checked": PIN["checks"],
            "searches": 0,
            "elapsed_ms": round(1000 * (time.monotonic() - start), 1),
        }

    def prove(self, number):
        target = THEOREMS[number]
        module = target["module"]
        n = target["checks"]
        start = time.monotonic()
        with TemporaryDirectory() as work:
            root = Path(work)
            _unpack(self.archive(), root)
            # Delete the module's prior evidence. Recheck all dependencies and the
            # new certificates together before returning anything to the caller.
            cert = root / "src/top100/certs" / (module + ".jsonl")
            cert.unlink()
            _run(
                self.checker,
                root,
                [
                    "verify",
                    "top100." + module,
                    "--force-search",
                    "--save-results",
                    "--jobs",
                    "1",
                    "--timeout",
                    "1",
                    "--activations",
                    "2000",
                ],
                {f"{n}/{n} OK", f"{n} searches performed", f"{n} certificates created"},
            )
            self._replay(root)
            proofs = [json.loads(s) for s in cert.read_text().splitlines()]
        return {
            "number": number,
            "module": module,
            "base_sha256": self.digest,
            "searches": n,
            "checked": PIN["checks"],
            "certificates": proofs,
            "elapsed_ms": round(1000 * (time.monotonic() - start), 1),
        }
