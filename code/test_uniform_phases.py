"""Exact finite checks for the Fourier argument of paper/uniform-mean.tex.

Use multiplicities of pairs (input index, exponent modulo m) as polynomial
coefficients. All identities are checked over the integers without evaluating
a complex exponential. No estimate for growing T is inferred from these tests.
"""

from collections import Counter
from functools import lru_cache
from math import gcd
import unittest


@lru_cache(None)
def divisors(m):
    return tuple(i for i in range(1, m+1) if m % i == 0)


@lru_cache(None)
def units(m):
    return tuple(i for i in range(m) if gcd(i, m) == 1)


@lru_cache(None)
def lifts(m, d, x):
    """Units modulo m reducing to the same residue as x modulo m/d."""
    assert d in divisors(m)
    return tuple(z for z in units(m) if (z-x) % (m//d) == 0)


def squarefree(d):
    return all(d % (p*p) != 0 for p in divisors(d) if p > 1)


def pull(m, g, d, c, q, r, x):
    """Compare the two sides of the pullback formula on every basis vector."""
    l = m//g
    d1 = gcd(d, g)
    d2 = d//d1
    assert gcd(c, l) == gcd(r-q, d1) == gcd(c*g, d2) == 1
    s = (r-q)*pow(c*g, -1, d2) % d2
    left = Counter((c*z % l, (r*(z-x)-q*z) % m)
                   for z in lifts(m, d, x))
    right = Counter((y, (-q*x + (r-q)*(z-x) + g*s*(y-c*x)) % m)
                    for z in lifts(m, d1, x)
                    for y in lifts(l, d2, c*x % l))
    return left, right


def ideal_step(n, h, d, x):
    """Enumerate one complete period of candidate digits with gcd h.

    Separate the common phase e(-x/d). The expected entries of this row
    of the ideal operator are identical after restricting to admissible inputs.
    """
    assert n % h == 0 and gcd(d, n//h) == 1
    out = Counter()
    for a in range(h, n*d+1, h):
        if gcd(a, n) != h:
            continue
        g = gcd(a, d)
        m = d//g
        if gcd(a//h, d) == g and gcd(m, n) == 1:
            out[m, -(a//g)*x % m] += 1
    expected = Counter({(m, y): len(units(n//h)) for m in divisors(d)
                        if gcd(m, n) == 1 for y in units(m)})
    return out, expected


class FourierTests(unittest.TestCase):
    def test_phase_transport(self):
        # Include extra prime powers from both sides of m = g*l.
        count = 0
        for m in (*range(1, 31), 36, 40, 42, 45, 60, 72, 90, 108, 120, 180):
            for g in divisors(m):
                for d in filter(squarefree, divisors(m)):
                    for c in {-1, *(u for u in (2, -3, 5) if gcd(u, m//g) == 1)}:
                        for q, r in ((1, 0), (0, -7), (0, 0), (-3, 8)):
                            if gcd(r-q, gcd(d, g)) != 1:
                                continue
                            for x in units(m) if m <= 30 else units(m)[::7]:
                                args = m, g, d, c, q, r, x
                                left, right = pull(*args)
                                self.assertEqual(left, right, args)
                                count += 1
        self.assertGreater(count, 10000)

    def test_local_cancellation(self):
        # At p||m only one of the p roots is missing. For p^2|m none is.
        for m in range(2, 101):
            for p in (j for j in divisors(m) if len(divisors(j)) == 2):
                for x in units(m):
                    for u in {1, p-1}:
                        residues = [u*((z-x)//(m//p)) % p for z in lifts(m, p, x)]
                        self.assertEqual(len(residues), len(set(residues)))
                        self.assertEqual(len(residues), p - int(m % (p*p) != 0))

    def test_frame(self):
        # Unnormalized matrix of the sum of the projections on a fiber.
        for m in range(1, 56):
            for d in divisors(m):
                for x in units(m):
                    fiber = lifts(m, d, x)
                    self.assertEqual(len(fiber)*len(units(m//d)), len(units(m)))
                    for z in fiber:
                        phases = Counter(r*(z-x) % m for r in range(d))
                        gap = gcd(z-x, m)
                        if x == z:
                            self.assertEqual(phases, {0: d})
                        else:
                            self.assertLess(gap, m)
                            self.assertEqual(phases, {u: d//(m//gap)
                                                      for u in range(0, m, gap)})

    def test_ideal_step(self):
        for n in (*range(1, 28), 36, 60, 72, 120):
            for h in divisors(n):
                for d in range(1, 28):
                    if gcd(d, n//h) != 1:
                        continue
                    for x in units(d):
                        actual, expected = ideal_step(n, h, d, x)
                        self.assertEqual(actual, expected, (n, h, d, x))


if __name__ == '__main__':
    unittest.main()
