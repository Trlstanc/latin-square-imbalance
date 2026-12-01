#!/usr/bin/env python3
"""Zero-dependency O(n^2) full-matrix verifier for optimal cyclic Latin square witnesses.

Verifies:
1. Every standalone witness file in `witnesses/SOLVED_*.txt` (n = 70, 76).
2. All 26 nontrivial cyclic witnesses (n = 4, 7, ..., 79) embedded in
   `LatinImbalance/AllOrdersLe79.lean`.

For each permutation pi of {0, ..., n-1}, constructs the full n x n Latin square
L[r][c] = (pi_inv[c] - r) mod n, checks every row and column is a bijection,
computes all n(n-1)/2 row-pair distances directly from symbol positions, and checks
exact rational equality I(L) == 4*n*(n-1)/9.
"""

from fractions import Fraction
from pathlib import Path
import re
import sys


def verify_permutation(pi: list[int], label: str) -> None:
    n = len(pi)
    assert n % 3 == 1, f"{label}: n={n} is not 1 mod 3"
    assert sorted(pi) == list(range(n)), f"{label}: pi is not a bijection of 0..{n-1}"

    # Build full n x n Latin square L[r][c] = (pi_inv[c] - r) mod n
    pi_inv = [0] * n
    for x, col in enumerate(pi):
        pi_inv[col] = x
    L = [[(pi_inv[c] - r) % n for c in range(n)] for r in range(n)]

    # Verify Latin property (rows and columns are bijections)
    target_set = set(range(n))
    for r in range(n):
        assert set(L[r]) == target_set, f"{label}: row {r} is not Latin"
    for c in range(n):
        assert {L[r][c] for r in range(n)} == target_set, f"{label}: col {c} is not Latin"

    # Compute exact row positions pos[r][s]
    pos = [[0] * n for _ in range(n)]
    for r in range(n):
        for c in range(n):
            pos[r][L[r][c]] = c

    # Compute all unordered row-pair distances and exact rational imbalance
    d_lo = (n * (n + 1) - 2) // 3
    d_hi = (n * (n + 1) + 4) // 3
    mu = Fraction(n * (n + 1), 3)
    imbalance = Fraction(0)
    dist_counts: dict[int, int] = {}

    for r1 in range(n):
        p1 = pos[r1]
        for r2 in range(r1 + 1, n):
            p2 = pos[r2]
            d = sum(abs(p1[s] - p2[s]) for s in range(n))
            dist_counts[d] = dist_counts.get(d, 0) + 1
            imbalance += abs(Fraction(d) - mu)

    expected = Fraction(4 * n * (n - 1), 9)
    assert set(dist_counts.keys()) <= {d_lo, d_hi}, (
        f"{label}: distances {sorted(dist_counts)} outside {{{d_lo}, {d_hi}}}"
    )
    assert imbalance == expected, f"{label}: I={imbalance} != {expected}"
    print(
        f"[OK] {label:22s} | n={n:2d} | dists={{{d_lo}:{dist_counts.get(d_lo,0)}, "
        f"{d_hi}:{dist_counts.get(d_hi,0)}}} | I = {imbalance} == 4n(n-1)/9"
    )


def main() -> int:
    root = Path(__file__).resolve().parent.parent

    print("=== Verifying standalone witness files ===")
    for path in sorted((root / "witnesses").glob("SOLVED_*.txt")):
        text = path.read_text()
        pi = [int(tok) for tok in re.findall(r"\d+", text)]
        verify_permutation(pi, path.name)

    print("\n=== Verifying all 27 witnesses in LatinImbalance/AllOrdersLe79.lean ===")
    lean_text = (root / "LatinImbalance" / "AllOrdersLe79.lean").read_text()
    pattern = re.compile(r"theorem latin(\d+)\s*:.*?!\[([^\]]+)\]", re.S)
    matches = pattern.findall(lean_text)
    assert len(matches) == 27, f"Expected 27 witnesses (n=1..79), found {len(matches)}"
    for n_str, body in matches:
        pi = [int(tok) for tok in re.findall(r"\d+", body)]
        assert len(pi) == int(n_str), f"Length mismatch for latin{n_str}: {len(pi)}"
        verify_permutation(pi, f"AllOrdersLe79.latin{n_str}")

    print("\nAll witnesses independently verified in exact O(n^2) rational arithmetic!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
