from collections import Counter
from cmath import exp, pi
from fractions import Fraction as Q
from itertools import product
import json
from math import gcd, lcm, prod
from pathlib import Path
import unittest

from clock_drift import clock_moments
from full_reset import (band_tuple, exact_clock, grid_records, harmonic_step,
                        image_class, inner, posterior_at_cutoffs, report, stationary)
from quantitative import image
from reverse_coding import prefix, primes_below
from typical_windows import rough_tree, suffix_labels
from windows import density, subsets


class FullResetTests(unittest.TestCase):
    def test_stationary_lifts(self):
        for m in (1, 3, 5, 9, 15, 27, 45, 63, 75, 81):
            old = stationary(m)
            new = [Q() for _ in old]
            for a in range(m):
                for x, p in enumerate(old):
                    new[(1-a*x) % m] += p/m
            self.assertEqual(old, new)
            for c in range(m):
                d = m//gcd(m, c)
                coefficient = Q(1, d)*prod(Q(p, p+1) for p in primes_below(d+1)
                                              if d % p == 0)
                observed = sum(float(weight)*exp(-2j*pi*c*x/m)
                               for x, weight in enumerate(old))
                self.assertLess(abs(observed-float(coefficient)*exp(-2j*pi*c/m)), 1e-11)

    def test_nonunit_fourier_step(self):
        for m in (9, 15, 35, 45, 63):
            a = list(range(2, 18))
            total = sum(Q(1, b) for b in a)
            old = [Q(2*(x+1), m*(m+1)) for x in range(m)]
            new = harmonic_step(old, a)

            def fourier(law, d, c):
                return sum(float(v)*exp(-2j*pi*c*x/d) for x, v in enumerate(law))

            for c in range(m):
                if gcd(m, c) > 1:
                    continue
                expected = 0
                for b in a:
                    g = gcd(b, m)
                    expected += fourier(old, m//g, (-b*c//g) % (m//g))/float(b*total)
                observed = fourier(new, m, c)
                self.assertLess(abs(observed-exp(-2j*pi*c/m)*expected), 1e-10)

    def test_projecting_prior_then_advancing(self):
        for z in (2, 3, 5):
            for w in subsets(3, 10):
                old = tuple(a for a in w if a < 7)
                recent = tuple(a for a in w if a >= 7)
                c, modulus = image_class(w, 7, z)
                supported = 1
                # Independently take the small part of the full old product.
                u = prod(old)
                for p in primes_below(z+1):
                    if p == 2:
                        continue
                    while u % p == 0:
                        supported *= p
                        u //= p
                _, m = image_class(recent, 1, z)
                self.assertEqual(modulus, supported*m)
                self.assertEqual(c, image(recent, image(old, 0) % supported) % modulus)

    def test_four_copy_kernel(self):
        words = list(subsets(3, 6))
        for group in product(words, repeat=4):
            entries = [image_class(w, 1, 3) for w in group]
            m = lcm(*(e[1] for e in entries))
            self.assertEqual(m*inner(entries),
                             sum(prod(density(w, x) for w in group) for x in range(m)))
            direct = prod(p**(n-1) for (p, _), n in suffix_labels(group, 3).items())
            self.assertEqual(rough_tree(group, 3), direct)

    def test_posterior_moment_decreases(self):
        row = posterior_at_cutoffs(14, 8, [8, 12, 18, 28], 3)
        values = [Q(x) for x in row['sum_squares']]
        self.assertGreater(values[0], values[-1])
        self.assertTrue(all(x >= y for x, y in zip(values, values[1:])))

    def test_joint_clock_by_enumerating_words(self):
        distances = [1, 2, 4]
        for odd_only in (False, True):
            hist = Counter()
            starts = [(0, Q(1))] if odd_only else ([(v, Q(1, 2**(v+1)))
                                                   for v in range(4)] + [(4, Q(1, 16))])
            for w in subsets(1, 16):
                for v, weight in starts:
                    hist[band_tuple(w, v, distances)] += weight/(16*prod(w))
            self.assertEqual(hist, exact_clock(distances, odd_only))

    def test_marked_clock_against_moments(self):
        for odd_only in (True, False):
            distances = [2, 4, 5]
            law = exact_clock(distances, odd_only)
            table = list(clock_moments(5, exact=True, odd_only=odd_only))
            for index, d in enumerate(distances):
                for cost_index, cost in enumerate((lambda c, g: c, lambda c, g: c-g,
                                                   lambda c, g: (c-g)**2), start=1):
                    value = sum(w*cost(*x[index]) for x, w in law.items())
                    self.assertEqual(value, table[d][cost_index])

    def test_stopping_band_vs_digit_record(self):
        for k in range(6, 11):
            distances = (1, 3, 4, 5)
            for odd_only in (False, True):
                direct = Counter()
                for x in range(1, (1 << k)+1, 2 if odd_only else 1):
                    word, _ = prefix(1 << k, x, 32)
                    direct[band_tuple(word, (x & -x).bit_length()-1, distances)] += 1
                self.assertEqual(grid_records(k, distances, odd_only), direct)

    def test_saved_report(self):
        path = Path(__file__).resolve().parents[1]/'data'/'full_reset.json'
        self.assertEqual(json.loads(path.read_text()), json.loads(json.dumps(report())))


if __name__ == '__main__':
    unittest.main()
