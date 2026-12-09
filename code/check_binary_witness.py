#!/usr/bin/env python3
"""Compare the retained Lean binary witness and JSON, then recompute Zorn products."""

from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
WITNESS_HASH = "bc5911afa4b35c59c62e456562af37b3ee5f231f900551a44a63125593d68cbc"


def verify(ok, message):
    if not ok:
        raise ValueError(message)


def dot(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True))


def cross(u, v):
    return [u[(i + 1) % 3] * v[(i + 2) % 3] - u[(i + 2) % 3] * v[(i + 1) % 3]
            for i in range(3)]


def zorn(left, right):
    a, u, v, b = left[0], left[1:4], left[4:7], left[7]
    c, x, y, d = right[0], right[1:4], right[4:7], right[7]
    vy, ux = cross(v, y), cross(u, x)
    return ([a * c + dot(u, y)]
            + [a * x[i] + d * u[i] - vy[i] for i in range(3)]
            + [c * v[i] + b * y[i] + ux[i] for i in range(3)]
            + [dot(v, x) + b * d])


def main():
    raw = (ROOT / "data/D19_F2.json").read_bytes()
    verify(sha256(raw).hexdigest() == WITNESS_HASH, "binary JSON hash mismatch")
    witness = json.loads(raw)
    verify(witness["field"] == 2 and witness["shape"] == [8, 8, 8],
           "unexpected field or tensor shape")
    terms = witness["terms"]
    verify(witness["rank"] == len(terms) == 19, "unexpected number of terms")

    lean = (ROOT / "lean/OctonionRank/Certificates/F2Witness.lean").read_text()
    for mode in "abc":
        match = re.search(
            rf"def f2{mode.upper()} : Fin 19 → Vec 8 ℤ := !\[(.*?)\n\s*\n",
            lean, re.DOTALL,
        )
        verify(match is not None, f"missing Lean witness table for {mode}")
        rows = [json.loads("[" + row + "]")
                for row in re.findall(r"!\[([01, ]+)\]", match.group(1))]
        verify(rows == [term[mode] for term in terms], f"witness mismatch for {mode}")
        verify(all(len(row) == 8 and any(row) for row in rows),
               f"invalid or zero witness vector for {mode}")

    basis = [[int(i == j) for j in range(8)] for i in range(8)]
    for i, j, k in product(range(8), repeat=3):
        expected = zorn(basis[i], basis[j])[k] % 2
        actual = sum(t["a"][i] * t["b"][j] * t["c"][k] for t in terms) % 2
        verify(actual == expected, f"Zorn tensor mismatch at {(i, j, k)}")
    print("Matched all 456 witness constants and checked all 512 Zorn tensor coordinates.")


if __name__ == "__main__":
    main()
