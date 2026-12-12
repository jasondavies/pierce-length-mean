from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from math import gcd, lcm, prod
from pathlib import Path
import unittest

from all_primes import phase, projection, units
from reverse_coding import affine, prefix
from universal import (count_grid, count_model, divide, frequency_block, local_check,
                       overlap, push, report, suffix_checks)
from windows import subsets


class UniversalTests(unittest.TestCase):
    def test_reduced_trajectory(self):
        for n in range(1, 160):
            for x in range(1, n + 1):
                u, states = prefix(n, x, 10)
                w, h, z = divide(n, x, 10)
                self.assertEqual(u, w)
                p, c = affine(w)
                self.assertEqual(h, gcd(n, p))
                self.assertEqual(states[-1], h * z)
                self.assertEqual(z, n // h * c + (-1)**len(w) * (p // h) * x)
                self.assertEqual(push(n, w), (p // h, c % (p // h)))

    def test_open_grid(self):
        for n, lo, hi in product(range(2, 95), (1, 2, 3), (5, 8)):
            actual = Counter()
            for x in range(1, (n - 1) // lo + 1):
                w, h, z = divide(n, x, hi)
                if 0 < z * hi < n // h:
                    actual[w, z] += 1
            predicted = Counter()
            for w in subsets(lo, hi):
                den = n // gcd(n, prod(w))
                b, c = push(n, w)
                for z in range(1, (den - 1) // hi + 1):
                    if (z - den * c) % b == 0:
                        predicted[w, z] += 1
            self.assertEqual(actual, predicted)

    def test_suffix(self):
        report = suffix_checks()
        self.assertGreater(report["distinct_to_equal_denominators"], 1000)
        self.assertGreater(report["pairs"], report["nonzero"])

    def test_direct_squares(self):
        # Include signed inputs for the common-ending identity.
        inputs = [(2, (3, 2), 4), (3, (4, 2), -7), (4, (3, 0), 1),
                  (5, (2, 0), -2), (6, (5, 1), 3), (1, (9, 2), -1)]
        for w in ((2,), (3, 4), (4, 6), (5, 6, 8)):
            p = prod(w)
            rows = [(push(n, w, cl), coeff) for n, cl, coeff in inputs]
            m = lcm(*(d for (d, _), _ in rows))
            left = sum(sum(d * coeff for (d, y), coeff in rows if (x - y) % d == 0)**2
                       for x in range(m))
            right = 0
            for z in range(p):
                active = [(cl, coeff) for n, cl, coeff in inputs if z % gcd(n, p) == 0]
                right += sum(a * b * overlap(c, d) for c, a in active for d, b in active)
            self.assertEqual(left, right * m)

    def test_frequency_block(self):
        # Direct Fourier integration of one residue class, including p=2.
        for n, a, d in product((1, 2, 3, 4, 6, 10, 15), range(1, 13), range(1, 33)):
            block = frequency_block(n, a, d)
            for b, y in ((1, 0), (4, 1), (9, 5), (10, 3), (21, 7)):
                if gcd(b, n) != 1:
                    continue
                period, c = push(n, (a,), (b, y))
                for x in units(d):
                    observed = phase(-x * c, d) if period % d == 0 else 0
                    expected = 0
                    if block:
                        m, j = block
                        if b % m == 0:
                            expected = phase(-x, d) * phase(-j * x * y, m)
                    self.assertLess(abs(observed - expected), 1e-11)

    def test_ideal_distribution(self):
        for n in range(1, 25):
            for h in range(1, n + 1):
                if n % h:
                    continue
                for d in range(1, 22):
                    if gcd(d, n // h) != 1:
                        continue
                    numbers = [a for a in range(h, n * d + 1, h) if gcd(n, a) == h]
                    hist = Counter(frequency_block(n, a, d) for a in numbers)
                    per_entry = len(units(n // h))
                    self.assertEqual(len(numbers), d * per_entry)
                    for m in range(1, d + 1):
                        if d % m == 0 and gcd(m, n) == 1:
                            for y in units(m):
                                self.assertEqual(hist.pop((m, y)), per_entry)
                    self.assertFalse(set(hist) - {None})

    def test_even_lift_frames(self):
        for m, d in ((2, 2), (4, 2), (6, 6), (12, 6), (120, 30), (210, 42)):
            f = {x: (2*x-3) + 1j*(5-x) for x in units(m)}
            norm = sum(abs(z)**2 for z in f.values())
            total = sum(abs(z)**2 for r in range(d) for z in projection(f, m, d, r).values())
            self.assertAlmostEqual(total / norm, d * len(units(m // d)) / len(units(m)))

    def test_laws(self):
        for n in (12, 16, 35, 67, 125, 360):
            compare = Counter()
            for w in subsets(1, 10):
                compare[len(w), gcd(n, prod(w))] += Q(1, 10 * prod(w))
            self.assertEqual(count_model(n, 10), compare)
            records = [divide(n, x, 10) for x in range(1, n + 1)]
            grid, dead = count_grid(n, 10)
            self.assertEqual(dead, Q(sum(z == 0 for _, _, z in records), n))
            hist = Counter((len(w), h) for w, h, _ in records)
            self.assertEqual(grid, {k: Q(v, n) for k, v in hist.items()})

    def test_two_intervals(self):
        for n in (80, 105, 140, 210, 2310):
            for lo, mid, hi in ((1, 5, 8), (2, 6, 9), (3, 7, 10)):
                local_check(n, lo, mid, hi)

    def test_report(self):
        saved = Path(__file__).resolve().parents[1] / "data" / "universal.json"
        self.assertEqual(report(), json.loads(saved.read_text()))


if __name__ == "__main__":
    unittest.main()
