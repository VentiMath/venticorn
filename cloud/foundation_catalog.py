"""Resolve curated foundations against the exact library checked by the publisher."""

import io
import json
from pathlib import PurePosixPath
import re
from zipfile import ZipFile

from cloud.proof_library import ProofError

REFERENCE = re.compile(
    r"((?:[a-z0-9_]+/)*[a-z0-9_]+\.ac):([a-zA-Z_]\w*)(?:\.([a-zA-Z_]\w*))?",
    re.ASCII,
)
TEXT_FIELDS = {"slug", "name", "section", "statement", "assumptions", "description"}


def _resolve(archive, symbol):
    match = REFERENCE.fullmatch(symbol) if isinstance(symbol, str) else None
    if not match:
        raise ProofError("Invalid foundation reference.")
    path, name, member = match.groups()
    source = PurePosixPath("src", path)
    if source.name == "interface.ac" or str(source) not in archive.namelist():
        raise ProofError(f"Missing foundation implementation for {symbol}.")
    text = re.sub(r"//.*", "", archive.read(str(source)).decode())
    if member == "induction":
        kind = "induction"
        pattern = rf"^inductive {name}\b"
    elif member:
        kind = "assumption"
        pattern = rf"^typeclass \w+: {name}\b[^\n]*\{{"
    else:
        kind = "theorem"
        pattern = rf"^theorem {name}\b"
    matches = list(re.finditer(pattern, text, re.M))
    if len(matches) != 1:
        raise ProofError(f"Unknown or ambiguous foundation reference {symbol}.")
    start = matches[0].start()
    ref = {"symbol": symbol, "kind": kind}
    if kind == "assumption":
        end = text.find("\n}", start)
        field = re.search(rf"^ +{member}\s*[({{]", text[start:end], re.M)
        if end == -1 or not field:
            raise ProofError(f"Unknown structure law {symbol}.")
        start += field.start()
    elif kind == "theorem":
        store = source.parent / "certs" / (source.stem + ".jsonl")
        rows = archive.read(str(store)).splitlines()
        goals = [i for i, row in enumerate(rows) if json.loads(row)["goal"] == name]
        if len(goals) != 1:
            raise ProofError(f"Expected a unique checked goal for {symbol}.")
        ref["goalIndex"] = goals[0]
    ref["line"] = text.count("\n", 0, start) + 1
    return ref


def resolve_foundations(data, topics, entries):
    """Return signed catalog entries with checked references and one vote per topic."""
    if not isinstance(entries, list) or not 0 < len(entries) <= 200:
        raise ProofError("Invalid foundation list.")
    results = {}
    with ZipFile(io.BytesIO(data)) as archive:
        for item in entries:
            if (
                not isinstance(item, dict)
                or set(item) - TEXT_FIELDS - {"symbols", "relatedTopics"}
                or any(
                    not isinstance(item.get(k), str)
                    or not 0 < len(item[k].strip()) <= 512
                    for k in TEXT_FIELDS
                )
                or not re.fullmatch(r"[a-z][a-z0-9]*(?:-[a-z0-9]+)*", item["slug"])
                or item["slug"] in results
            ):
                raise ProofError("Invalid or duplicate foundation.")
            links = item.get("relatedTopics", [])
            if (
                not isinstance(links, list)
                or any(type(n) is not int or n not in topics for n in links)
                or links != sorted(set(links))
            ):
                raise ProofError("Invalid related Top 100 topics.")
            symbols = item.get("symbols")
            if not isinstance(symbols, list) or not 1 <= len(symbols) <= 24:
                raise ProofError("Invalid foundation references.")
            refs = [_resolve(archive, s) for s in symbols]
            if len(set(symbols)) != len(refs) or not any(
                r["kind"] == "theorem" for r in refs
            ):
                raise ProofError(
                    "Each foundation needs a named theorem and distinct references."
                )
            entry = {k: v for k, v in item.items() if k != "symbols"}
            results[item["slug"]] = {**entry, "references": refs}
    return results


def from_export(entries):
    """Re-resolve every source and goal when bootstrapping a signed export."""
    try:
        return [
            {
                **{k: v for k, v in item.items() if k != "references"},
                "symbols": [ref["symbol"] for ref in item["references"]],
            }
            for item in entries.values()
        ]
    except (TypeError, AttributeError, KeyError) as exc:
        raise ProofError("Malformed foundation export.") from exc
