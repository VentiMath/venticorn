"""One named theorem per request. VentiCorn owns parsing, search and replay."""

from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
import time

from cloud.proof_library import (
    ProofError,
    ProverTimeout,
    _confirm,
    _execute,
)

MAX_SOURCE = 8192
MAX_CERTIFICATES = 64
MAX_OUTPUT = 512 * 1024
IDENT = r"[A-Za-z_][A-Za-z_0-9]*"
MODULE = rf"{IDENT}(?:\.{IDENT})*"
IMPORT = re.compile(
    rf"(?:from\s+({MODULE})\s+import\s+{IDENT}(?:\s*,\s*{IDENT})*|import\s+({MODULE}))"
)
# This subset uses the same identifier boundaries as the release lexer. Digit
# runs at the start of a token are numerals, so e.g. '1axiom' is two tokens.
TOKEN = re.compile(rf"{IDENT}|[0-9]+|\S")
FORBIDDEN = frozenset(
    """
    axiom theorem lemma define type structure import class attributes numerals
    from solve problem inductive constraint typeclass extends lib instance
""".split()
)


class InvalidSubmission(ValueError):
    """A request outside the accepted single-theorem language."""


class Unproved(Exception):
    """A failed proof attempt. Expose only diagnostics about the submitted file."""

    def __init__(self, reason, line=None, goal=None):
        self.details = {"status": "unverified", "reason": reason}
        if line is not None:
            self.details["line"] = line
        if goal:
            self.details["goal"] = goal[:240]


@dataclass(frozen=True)
class Submission:
    source: str
    name: str
    imports: frozenset[str]


def parse(data):
    if len(data) > MAX_SOURCE:
        raise InvalidSubmission("Source exceeds 8192 bytes.")
    try:
        text = data.decode("utf-8").replace("\r\n", "\n")
    except UnicodeDecodeError:
        raise InvalidSubmission("Expected UTF-8 Acorn source.") from None
    # Remove comments once, retaining original line numbers for diagnostics.
    # The checked text is exactly the text passed through the admission filter.
    source = "\n".join(line.partition("//")[0] for line in text.split("\n"))
    if re.search(r"[^\t\n -~∪∩∖∈∉∋∌⊆⊇⊂⊃]", source):
        raise InvalidSubmission("Unsupported identifier or control character.")
    lines = source.split("\n")
    imports = set()
    for index, line in enumerate(lines):
        line = line.strip()
        if not line:
            continue
        if match := IMPORT.fullmatch(line):
            imports.add(match[1] or match[2])
        elif not re.fullmatch(rf"numerals\s+{IDENT}", line):
            break
    tokens = TOKEN.findall("\n".join(lines[index:]))
    if len(tokens) < 5 or tokens[0] != "theorem" or not re.fullmatch(IDENT, tokens[1]):
        raise InvalidSubmission("Supply imports and one named Acorn theorem.")
    if len(tokens) > 1800 or len(imports) > 16:
        raise InvalidSubmission("Too many tokens or imports.")
    if FORBIDDEN.intersection(tokens[1:]):
        raise InvalidSubmission(
            "Extra declarations, axioms and inline imports are forbidden."
        )

    # Accept one claim and an optional proof. Do not count braces in comments,
    # or allow a second statement after either closing brace.
    closing = {"(": ")", "[": "]", "{": "}"}
    stack = []
    state = "header"
    for token in tokens[2:]:
        if not stack:
            if state == "claim":
                if token != "by":
                    raise InvalidSubmission("Expected only an optional by block.")
                state = "by"
                continue
            if state == "proof" or (state == "by" and token != "{"):
                raise InvalidSubmission("Expected one proof block.")
            if token == "{":
                state = "proof" if state == "by" else "claim"
        if token in closing:
            stack.append(closing[token])
            if len(stack) > 48:
                raise InvalidSubmission("Nesting is too deep.")
        elif token in closing.values() and (not stack or stack.pop() != token):
            raise InvalidSubmission("Unmatched delimiter.")
    if stack or state not in ("claim", "proof"):
        raise InvalidSubmission("Incomplete theorem or proof.")
    return Submission(source, tokens[1], frozenset(imports))


def _failure(result):
    # Never echo CLI output, private paths, internal exceptions or partial proofs.
    if result.returncode == 1:
        issue = re.search(r"^submission\.ac, line (\d+): (.*)$", result.stdout, re.M)
        if issue:
            line, message = int(issue[1]), issue[2]
            if " could not be verified (" in message:
                goal, cause = message.rsplit(" could not be verified (", 1)
                if cause.startswith("timeout"):
                    raise Unproved("timeout", line, goal)
                if cause.startswith("hit activation cap"):
                    raise Unproved("activation_limit", line, goal)
                raise Unproved("search_incomplete", line, goal)
            if "prover found inconsistent assumptions" in message:
                raise Unproved("inconsistent_assumptions", line)
            if (
                "Build failed." in result.stdout.splitlines()
                and "had an error" not in message
            ):
                raise Unproved("invalid_source", line)
    raise ProofError("VentiCorn could not complete the search.")


def _include_imports(root):
    """Pin package interfaces for the new root file from the clean input.

    A request can import a package directly even when none of the saved
    root modules depend on it. Never copy the manifest produced by search.
    """
    src = root / "src"
    manifest = src / "certs/manifest.json"
    packages = list(src.rglob("interface.ac"))
    if packages:
        base = json.loads(manifest.read_bytes())
        for path in packages:
            key = ".".join(path.parent.relative_to(src).parts)
            stamp = json.loads((path.parent / "certs/manifest.json").read_bytes())
            base["dependencies"][key] = stamp["interface"]
        manifest.write_text(json.dumps(base, sort_keys=True))


def run(library, submission, *, shallow=False):
    start = time.monotonic()
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        library.unpack(root)
        src = root / "src"
        available = {
            ".".join(p.relative_to(src).with_suffix("").parts).removesuffix(
                ".interface"
            )
            for p in src.rglob("*.ac")
        }
        if not submission.imports <= available:
            raise InvalidSubmission(
                "Only modules in the current library may be imported."
            )
        cert = src / "certs/submission.jsonl"
        if "submission" in available or cert.exists():
            raise ProofError("The temporary module name is reserved.")
        data = submission.source.encode()
        (src / "submission.ac").write_bytes(data)
        args = [
            "verify",
            "submission",
            "--force-search",
            "--save-results",
            "--fail-fast",
            "--jobs",
            "1",
            "--timeout",
            "2",
            "--activations",
            "2000",
        ]
        if shallow:
            args.append("--shallow")
        try:
            result = _execute(library.checker, root, args, timeout=15, submitted=True)
        except ProverTimeout:
            raise Unproved("timeout") from None
        if result.returncode:
            _failure(result)
        if not cert.is_file() or not cert.stat().st_size:
            raise Unproved("no_certificate")
        if cert.stat().st_size > MAX_OUTPUT:
            raise Unproved("certificate_limit")
        rows = cert.read_bytes().splitlines()
        n = len(rows)
        if n > MAX_CERTIFICATES:
            raise Unproved("certificate_limit")
        _confirm(
            result,
            {
                "force-searching: submission",
                "rebuilt modules: 1",
                f"{n}/{n} OK",
                f"{n} searches performed",
                f"{n} certificates created",
            },
        )
        proofs = [json.loads(row) for row in rows]
        if not proofs or proofs[-1].get("goal") != submission.name:
            raise Unproved("missing_final_goal")

        # Only the new certificates travel to a second, pristine project.
        # In particular, never accept an updated manifest or dependency from search.
        reused = library._ensure_verified()
        with TemporaryDirectory() as clean:
            replay = Path(clean)
            library.unpack(replay)
            _include_imports(replay)
            (replay / "src/submission.ac").write_bytes(data)
            (replay / "src/certs/submission.jsonl").write_bytes(cert.read_bytes())
            library._replay(replay, "submission", n)
    return {
        "status": "verified",
        "theorem": submission.name,
        "mode": "shallow" if shallow else "search",
        "base_sha256": library.digest,
        "base_reused": reused,
        "module_checked": n,
        "source_sha256": sha256(data).hexdigest(),
        "source": submission.source,
        "certificates": proofs,
        "checked": library.catalog()["checks"] + n,
        "catalog_checks": library.catalog_checks,
        "replayed_now": n + (0 if reused else library.catalog()["checks"]),
        "searches": n,
        "elapsed_ms": round(1000 * (time.monotonic() - start), 1),
    }
