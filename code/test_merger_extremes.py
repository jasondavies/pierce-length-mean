from collections import Counter
from fractions import Fraction
from itertools import product
import json
from math import exp, factorial, log, pi, prod, sqrt
from pathlib import Path
import unittest

from dyadic import trajectory, v2
from merger_extremes import (cutoff_counts, density, examples, ideal_hits,
                             normalizer, poisson_tail)
from windows import period_phase, subsets, valuation


class MergerExtremes(unittest.TestCase):
    def test_cutoff_against_direct(self):
        for k in range(1, 11):
            for d in range(1, k+1):
                for odd in (False, True):
                    result = cutoff_counts(k, d, odd)
                    literal = Counter()
                    for start in range(1, (1 << k)+1, 2 if odd else 1):
                        endpoint = next((m for m, q, *_ in trajectory(k, start)
                                         if q >= 1 << d), 0)
                        literal[endpoint] += 1
                    self.assertEqual(result, literal)

    def test_class_formula_at_positive_endpoints(self):
        for k, d in ((7, 2), (9, 3), (10, 3)):
            r = 1 << d
            for odd in (False, True):
                counts = cutoff_counts(k, d, odd)
                for m in range(1, 1 << (k-d)):
                    j = v2(m)
                    n, mu = 1 << (k-j), m >> j
                    expected = Fraction()
                    for word in subsets(1, r):
                        before = j-valuation(word)
                        if before < 0 or (odd and before != 0):
                            continue
                        mass = 1 if odd else Fraction(1, 1 << (1+before))
                        period, phase = period_phase(word)
                        if (mu-n*phase) % period == 0:
                            expected += mass*Fraction(period, r*prod(word))
                    self.assertEqual(expected, density(d, m, counts[m], odd))

    def test_suffix_identity(self):
        for r in range(3, 14):
            for a in range(2, r):
                cost = Fraction()
                for word in subsets(a+1, r):
                    mass = Fraction(a+1, r*prod(word))
                    period, _ = period_phase(word)
                    cost += mass**2*period*(1 << valuation(word))
                self.assertEqual(Fraction(r, a)*cost, Fraction(a+1, a))

    def test_ideal_inclusion_law(self):
        size = 3
        for p in (3, 5, 7):
            dist = ideal_hits(p, size)
            direct = Counter()
            for y, *digits in product(range(p), repeat=size+1):
                hits = 0
                for i, b in enumerate(digits):
                    y = (1-b*y) % p
                    hits |= (y == 1) << i
                direct[hits] += Fraction(1, p**(size+1))
            self.assertEqual(direct, dist)
            incl = {b: sum(mass for c, mass in dist.items() if c & b == b)
                    for b in range(1 << size)}
            for b in incl:
                self.assertLessEqual(incl[b], Fraction(2, p)**b.bit_count())
                for n in range(b.bit_count()+1, size+2):
                    partial = sum(mass*(-1)**(c.bit_count()-b.bit_count())
                                  for c, mass in incl.items()
                                  if c & b == b and c.bit_count() < n)
                    error = sum(mass for c, mass in incl.items()
                                if c & b == b and c.bit_count() == n)
                    self.assertLessEqual(abs(partial-dist[b]), error)

    def test_proxy_math(self):
        for s in (100, 1000, 10**8):
            u = normalizer(s)
            ratio = log(2)*sqrt(2*s)*exp(-u*u/2)/((1+log(2))*sqrt(2*pi)*u*u)
            self.assertAlmostEqual(ratio, 1.)
        for mean, threshold in ((1., 3), (5., 11), (16., 18)):
            cdf = exp(-mean)*sum(mean**i/factorial(i) for i in range(threshold))
            self.assertAlmostEqual(1-cdf, poisson_tail(mean, threshold))

    def test_saved_examples(self):
        path = Path(__file__).resolve().parents[1]/"data"/"merger_extremes.json"
        self.assertEqual(examples(), json.loads(path.read_text()))


if __name__ == "__main__":
    unittest.main()
