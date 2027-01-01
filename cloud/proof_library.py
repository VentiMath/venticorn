"""A signed library shared across requests, with private proof workspaces."""

import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory, TemporaryFile
from threading import Lock
import time
import zipfile


MAX_BYTES = 4 * 1024 * 1024
MAX_FILE_BYTES = 16 * 1024 * 1024
MAX_EXPANSION_RATIO = 64


class ProofError(Exception):
    """The stored project or a VentiCorn result failed validation."""


def check_expansion(archive):
    """Bound inflation by the bytes stored for each file, independent of its peers."""
    for entry in archive.infolist():
        if (
            entry.file_size > MAX_FILE_BYTES
            or entry.file_size > MAX_EXPANSION_RATIO * entry.compress_size
        ):
            raise ProofError("Unsafe archive entry size or compression ratio.")


def validate(data, catalog):
    if (
        not isinstance(data, bytes)
        or not 0 < len(data) == catalog["bytes"] <= MAX_BYTES
        or hashlib.sha256(data).hexdigest() != catalog["sha256"]
    ):
        raise ProofError("The archive does not match the signed catalog.")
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


def _unpack(data, root, catalog):
    with zipfile.ZipFile(io.BytesIO(validate(data, catalog))) as z:
        paths = set()
        check_expansion(z)
        for entry in z.infolist():
            name = entry.filename
            if name in paths or entry.is_dir() or entry.external_attr >> 28 != 8:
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
            with z.open(entry) as source, path.open("xb") as output:
                shutil.copyfileobj(source, output)
    config = (root / "acorn.toml").read_text()
    if (
        catalog["format"] != 27
        or config != f"project_format_version = {catalog['format']}\n"
    ):
        raise ProofError("Unsupported project settings.")
    sources = {
        x for x in paths if x.endswith(".ac") and not x.endswith("/interface.ac")
    }
    stores = {x for x in paths if x.endswith(".jsonl")}
    expected = {
        str(Path(x).parent / "certs" / (Path(x).stem + ".jsonl")) for x in sources
    }
    if len(sources) != catalog["implementations"] or stores != expected:
        raise ProofError("Certificate inventory mismatch.")
    if (
        sum(len((root / x).read_bytes().splitlines()) for x in stores)
        != catalog["checks"]
    ):
        raise ProofError("Certificate count mismatch.")
    if {x for x in sources if x.startswith("src/top100/theorem_")} != {
        "src/top100/" + t["module"] + ".ac" for t in catalog["theorems"]
    }:
        raise ProofError("Top 100 catalog mismatch.")
    for t in catalog["theorems"]:
        module = t["module"]
        name = module.replace("theorem_", "top100_", 1)
        code = (root / "src/top100" / (module + ".ac")).read_text()
        rows = (
            (root / "src/top100/certs" / (module + ".jsonl")).read_text().splitlines()
        )
        if (
            not rows
            or len(rows) != t["checks"]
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


def _run(exe, root, args, expected, *, submitted=False, timeout=30):
    _confirm(_execute(exe, root, args, submitted=submitted, timeout=timeout), expected)


def _candidate(exe, root, target, n):
    """Generate untrusted rows only. A separate process must replay them."""
    try:
        with TemporaryFile(dir=root) as log:
            try:
                subprocess.run(
                    [exe, "--cloud-candidate", target, str(n)],
                    cwd=root,
                    stdin=subprocess.DEVNULL,
                    stdout=log,
                    stderr=subprocess.DEVNULL,
                    env={"HOME": str(root), "PATH": os.defpath},
                    timeout=30,
                    check=True,
                )
            except subprocess.CalledProcessError as exc:
                # Never accept candidate rows from an unsuccessful process.
                log.seek(0)
                report = log.read(65537)
                marker = f"VENTICORN_CANDIDATE_TIMEOUT {target} {n}\n".encode()
                if len(report) <= 65536 and (
                    report == marker or report.endswith(b"\n" + marker)
                ):
                    raise ProverTimeout("Candidate goal timed out.") from exc
                raise
            log.seek(0)
            report = log.read(65537)
        marker = b"VENTICORN_CANDIDATE "
        if (
            len(report) > 65536
            or report.count(marker) != 1
            or not report.endswith(marker + f"{target} {n}\n".encode())
        ):
            raise ProofError("Incomplete candidate search.")
        return (root / "candidate.jsonl").read_bytes()
    except subprocess.TimeoutExpired as exc:
        raise ProverTimeout("Candidate search timed out.") from exc
    except (OSError, subprocess.CalledProcessError) as exc:
        raise ProofError("Candidate search failed.") from exc


def _check_replacement(helper, root, modules, digest, target, n):
    """Strictly check one generated module after verifying its entire project.

    A single frame followed by EOF enables statement-only loading of imports
    already checked on these exact bytes. The Rust worker fully checks the
    target and rejects skips, searches, unused certificates and count errors.
    No exports can enter or leave this disposable process.
    """
    from cloud.reuse import _unique

    if target not in modules or not target.startswith("top100.theorem_"):
        raise ProofError("Missing selected proof target.")
    request = dict(
        id=1,
        root=str(root.resolve()),
        contexts=dict.fromkeys(modules, digest),
        targets={target: n},
    )
    try:
        with TemporaryFile(dir=root) as log:
            subprocess.run(
                [helper, "serve"],
                cwd=root,
                input=json.dumps(request).encode() + b"\n",
                stdout=log,
                stderr=subprocess.DEVNULL,
                env={"HOME": str(root), "PATH": os.defpath},
                timeout=30,
                check=True,
            )
            log.seek(0)
            output = log.read(65537)
        if not output or len(output) > 65536 or not output.endswith(b"\n"):
            raise ProofError("Invalid replacement proof report.")
        marker = b"VENTICORN_REPLAY "
        lines = output.splitlines()
        if not lines[-1].startswith(marker) or output.count(marker) != 1:
            raise ProofError("Missing replacement proof report.")
        report = json.loads(lines[-1][len(marker) :], object_pairs_hook=_unique)
        # JSON booleans and floats can compare equal to Python integers.
        if (
            report != dict(id=1, checks={target: n}, imports_reused=0)
            or type(report["id"]) is not int
            or type(report["imports_reused"]) is not int
            or type(report["checks"][target]) is not int
        ):
            raise ProofError("Incomplete replacement proof report.")
    except subprocess.TimeoutExpired as exc:
        raise ProverTimeout("Replacement proof timed out.") from exc
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        raise ProofError("Replacement proof failed.") from exc


class Library:
    def __init__(self, data, checker, catalog, *, selected_modules=None, shared=None):
        self._selected_modules = selected_modules
        self._shared = shared
        self._data = validate(data, catalog)
        self.checker = str(Path(checker).resolve(strict=True))
        self._catalog = catalog
        self.digest = catalog["sha256"]
        self.catalog_checks = catalog.get("checks")
        # LiveCatalog constructs a new Library whenever the signed index changes.
        # Every obligation in these exact bytes must have strict replay evidence.
        self._check_lock = Lock()
        self._verified = False
        self.extended = None
        self.theorems = {t["number"]: t for t in catalog["theorems"]}
        if len(self.theorems) != len(catalog["theorems"]) or any(
            type(n) is not int
            or not 1 <= n <= 100
            or not re.fullmatch(rf"theorem_{n:03d}_[a-z0-9_]+", t["module"])
            for n, t in self.theorems.items()
        ):
            raise ProofError("Invalid Top 100 catalog.")

    def archive(self):
        return self._data

    def catalog(self):
        return self._catalog

    def unpack(self, root):
        _unpack(self._data, root, self._catalog)

    def theorem(self, number):
        t = self.theorems[number]
        with zipfile.ZipFile(io.BytesIO(self.archive())) as z:
            source = z.read("src/top100/" + t["module"] + ".ac").decode()
        return {**t, "sha256": self.digest, "source": source}

    def _replay(self, root, target=None, checks=None, *, timeout=45):
        n = self._catalog["checks"] if target is None else checks
        modules = self._catalog["implementations"] if target is None else 1
        args = ["check"]
        if target is not None:
            args.append(target)
        _run(
            self.checker,
            root,
            [*args, "--strict", "--jobs", "4"],
            {
                f"{n}/{n} OK",
                *([f"{n} certificates cached"] if n else []),
                "0 searches performed",
                f"rebuilt modules: {modules}",
            },
            submitted=target == "submission",
            # Only the trusted full library gets the longer budget. A supplied
            # module never enters that workspace, even on a cold worker.
            timeout=timeout if target is None else 30,
        )

    def _ensure_verified(self, *, force=False):
        reused, _ = self._verify_base(force=force)
        return reused

    def _verify_base(self, *, target=None, force=False):
        """Return exact-project reuse and the checks saved by other projects."""
        with self._check_lock:
            if self._shared is not None:
                self._shared.validate()
            if self._verified and not force:
                return True, 0
            self._verified = False
            saved = 0
            with TemporaryDirectory() as work:
                root = Path(work)
                self.unpack(root)
                # Only the saved, signed project participates. Audits, submitted
                # source and generated replacements never seed shared evidence.
                plan = None
                timeout = 45
                if target is not None and self._shared is not None and not force:
                    start = time.monotonic()
                    entry = dict(
                        module="top100." + target["module"], checks=target["checks"]
                    )
                    plan = self._shared.plan(root, self._catalog, entry)
                    timeout -= time.monotonic() - start
                    if timeout <= 0:
                        raise ProverTimeout("Project verification timed out.")
                if (
                    plan is not None
                    and sum(plan.targets.values()) < self._catalog["checks"]
                ):
                    # Keep the target and its package. Release exports before
                    # starting search so compact requests retain no extra worker.
                    try:
                        count, _ = self._shared.worker.check(
                            root, plan, timeout=timeout
                        )
                    finally:
                        self._shared.worker.close()
                    saved = self._catalog["checks"] - count
                else:
                    self._replay(root, timeout=timeout)
                if plan is not None:
                    self._shared.publish(plan.identities)
            self._verified = True
            return False, saved

    def check(self):
        start = time.monotonic()
        self._ensure_verified(force=True)
        return {
            "sha256": self.digest,
            "checked": self._catalog["checks"],
            "searches": 0,
            "elapsed_ms": round(1000 * (time.monotonic() - start), 1),
        }

    def prove(self, number):
        target = self.theorems[number]
        module = target["module"]
        n = target["checks"]
        start = time.monotonic()
        # A candidate can use statement-only imports only after this exact
        # project (including every dependency proof) has passed strict replay.
        reused, saved = self._verify_base(target=target)
        helper = os.getenv("VENTICORN_REPLAY")
        candidate = os.getenv("VENTICORN_CANDIDATE")
        with TemporaryDirectory() as work:
            root = Path(work)
            self.unpack(root)
            # Force fresh search. Only the new certificate file can leave this
            # workspace. Use the original signed sources for strict replay.
            cert = root / "src/top100/certs" / (module + ".jsonl")
            cert.unlink()
            if candidate and helper and self._selected_modules is not None:
                if "top100." + module not in self._selected_modules:
                    raise ProofError("Missing selected proof target.")
                replacement = _candidate(candidate, root, "top100." + module, n)
            else:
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
                        "3",
                        "--activations",
                        "2000",
                    ],
                    {
                        f"force-searching: top100.{module}",
                        "rebuilt modules: 1",
                        f"{n}/{n} OK",
                        f"{n} searches performed",
                        f"{n} certificates created",
                    },
                )
                replacement = cert.read_bytes()
        proofs = [json.loads(s) for s in replacement.splitlines()]
        if len(proofs) != n or proofs[-1]["goal"] != module.replace(
            "theorem_", "top100_", 1
        ):
            raise ProofError("Unexpected proof target.")
        with TemporaryDirectory() as clean:
            replay = Path(clean)
            self.unpack(replay)
            (replay / "src/top100/certs" / cert.name).write_bytes(replacement)
            target = "top100." + module
            if helper and self._selected_modules is not None:
                _check_replacement(
                    helper,
                    replay,
                    self._selected_modules,
                    self._catalog["sha256"],
                    target,
                    n,
                )
            else:
                self._replay(replay, target, n)
        return {
            "number": number,
            "module": module,
            "base_sha256": self.digest,
            "base_reused": reused,
            "shared_checks": saved,
            "module_checked": n,
            "searches": n,
            "checked": self._catalog["checks"],
            "catalog_checks": self.catalog_checks,
            "replayed_now": n + (0 if reused else self._catalog["checks"] - saved),
            "certificates": proofs,
            "elapsed_ms": round(1000 * (time.monotonic() - start), 1),
        }
