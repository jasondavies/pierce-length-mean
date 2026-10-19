#!/usr/bin/env python3
"""Independent finite checks of the paper's identities and counting bounds.

These exact-rational checks complement, rather than replace, the Lean proofs.
Run from any directory with Python 3; no third-party packages are required.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from fixed_a_inequality_check import S, mu_cross
from pierce_length_mean import L


def main():
    chains = {}
    orbit_count = 0
    for a in range(1, 201):
        chains[a] = []
        for b in range(1, a + 1):
            m, digits, expansion, denominator, budget = b, [], Fraction(0), 1, Fraction(1)
            while m:
                q, following = divmod(a, m)
                g = gcd(m, a)
                mu, reduced_a = m // g, a // g
                c = gcd(q, reduced_a)
                following_g = gcd(following, a)
                assert following_g == g * c
                assert a // following_g == reduced_a // c
                assert following // following_g == (reduced_a % mu) // c
                assert (reduced_a % mu) % c == 0
                assert q == reduced_a // mu
                assert (following == 0) == (mu == 1)
                if following:
                    budget *= Fraction(mu * c, reduced_a % mu)
                denominator *= q
                expansion += Fraction((-1) ** len(digits), denominator)
                digits.append(q)
                m = following
            assert expansion == Fraction(b, a)
            assert budget == Fraction(b, gcd(a, b))
            assert len(digits) == L(a, b)
            assert all(x < y for x, y in zip(digits, digits[1:]))
            assert len(digits) < 2 or digits[-1] >= digits[-2] + 2
            chains[a].append(tuple(digits))
            orbit_count += 1

    # Enumerate subsets directly, independently of the production DFS.
    counting_checks = 0
    for x in range(1, 17):
        strings = [s for k in range(x + 1) for s in combinations(range(1, x + 1), k)
                   if prod(s) <= x]
        assert len(strings) == S(x)
        for d in range(1, 6):
            complement = sum((Fraction(1, prod(s) * (s[-1] + 1))
                              for s in strings if len(s) == d), Fraction(0))
            tail = 1 - complement
            assert tail == mu_cross(x, d)
            for a, rows in chains.items():
                assert sum(len(row) <= d for row in rows) <= a * tail + 2 * len(strings)
                counting_checks += 1

    # Every cylinder is an interval of its stated length, including rational
    # endpoint conventions. Check its integer occupancy to within one point.
    cylinder_checks = 0
    for r in range(2, 9):
        prefixes = [s for k in range(r) for s in combinations(range(1, r), k)]
        assert sum((Fraction(1, prod(s) * r * (r + 1)) for s in prefixes),
                   Fraction(0)) == Fraction(1, r + 1)
        for a, rows in chains.items():
            counts = Counter(tuple(q for q in row if q <= r) for row in rows if r in row)
            for prefix in prefixes:
                expected = Fraction(a, prod(prefix) * r * (r + 1))
                assert abs(counts[prefix + (r,)] - expected) <= 1
                cylinder_checks += 1
    print(f"Passed: {orbit_count} exact orbit/expansion/gcd checks, "
          f"{counting_checks} counting bounds, {cylinder_checks} cylinder counts.")


if __name__ == "__main__":
    main()
