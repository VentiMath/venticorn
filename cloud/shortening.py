"""Verify that changes to format-27 certificates are deletions only."""

import json

from cloud.proof_library import ProofError


def _same(a, b):
    # Python equality alone would equate JSON true, 1 and 1.0.
    return json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)


def _subsequence(before, after):
    # Work backwards. A later reference can disambiguate two identical earlier
    # steps. Reject an ambiguous match if it cannot justify every remapped ID.
    old_ids = {}
    stop = len(before)
    for index in reversed(range(len(after))):
        step = after[index]
        choices = (
            [old_ids[index]] if index in old_ids else range(stop - 1, index - 1, -1)
        )
        for j in choices:
            if not index <= j < stop:
                continue
            entry = before[j]
            if not _same({**entry, "f": None}, {**step, "f": None}):
                continue
            src, dst = entry.get("f", []), step.get("f", [])
            if not isinstance(src, list) or not isinstance(dst, list):
                continue
            if len(src) != len(dst) or ("f" in entry) != ("f" in step):
                continue
            mapping = dict(zip(dst, src))
            if any(
                type(k) is not int
                or type(m) is not int
                or not 0 <= k < index
                or not 0 <= m < j
                or old_ids.get(k, m) != m
                or mapping[k] != m
                for k, m in zip(dst, src)
            ):
                continue
            old_ids.update(mapping)
            stop = j
            break
        else:
            return False
    return True


def removed_steps(before, after):
    """Verify unchanged goal order and metadata before strict release replay."""
    old, new = before.splitlines(), after.splitlines()
    if len(old) != len(new):
        raise ProofError("Certificate count changed.")
    removed = 0
    for a, b in zip(old, new):
        if a == b:
            continue
        try:
            previous, current = json.loads(a), json.loads(b)
            left, right = previous.pop("p"), current.pop("p")
            if (
                not _same(previous, current)
                or not isinstance(left, list)
                or not isinstance(right, list)
                or len(left) < len(right)
                or (
                    not _same(left, right)
                    if len(left) == len(right)
                    else not _subsequence(left, right)
                )
            ):
                raise ProofError("Expected proof-step deletions only.")
            removed += len(left) - len(right)
        except (TypeError, KeyError, ValueError, AttributeError) as exc:
            raise ProofError("Malformed certificate during shortening.") from exc
    return removed
