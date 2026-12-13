from collections import Counter
from fractions import Fraction as Q
import json
from math import gcd, prod
from pathlib import Path
import unittest

from reverse_coding import prefix
from spacing import frequency_counts, intervals, report, split, stopped
from windows import subsets


class SpacingTests(unittest.TestCase):
    def test_stops(self):
        for n in range(1, 200):
            for x in range(1, n+1):
                whole, _ = prefix(n, x, 18)
                for b1, b2 in ((1, 2), (6, 9), (9, 16), (20, 50)):
                    v, rest = split(whole, b1)
                    w, _ = split(rest, b2)
                    a, b, end = stopped(n, x, b1, b2, 18)
                    self.assertEqual((a, b), (v, w))
                    lower = len(split(whole, b1*b2)[0])
                    upper = len(split(whole, b1*b2*18)[0])
                    self.assertLessEqual(lower, len(v+w))
                    self.assertLessEqual(len(v+w), upper)
                    self.assertEqual(gcd(n, x*prod(v+w)), gcd(n, end))

    def test_atoms(self):
        for b1, b2 in ((1, 3), (3, 4), (5, 11), (20, 30), (4096, 4096)):
            for cutoff in (2, 4, 9, 12):
                real = Counter()
                for word in subsets(1, cutoff):
                    v, tail = split(word, b1)
                    w, _ = split(tail, b2)
                    real[v, w] += Q(1, cutoff*prod(word))
                atoms = intervals(b1, b2, cutoff)
                self.assertEqual(real, {pair: b-a for pair, (a, b) in atoms.items()})

    def test_frequencies(self):
        for r in range(1, 24):
            for h in (1, 3, 7, 15, 100):
                products = tuple(range(r, 2*r))
                distinct, pairs = frequency_counts(products, h)
                self.assertLessEqual(distinct, r*h)
                self.assertLessEqual(pairs, 2*sum(gcd(p, k) for p in products
                                                 for k in range(h, 2*h)))
                self.assertEqual(frequency_counts(products*3, h), (distinct, 9*pairs))

    def test_report(self):
        data = Path(__file__).resolve().parents[1] / 'data' / 'spacing.json'
        self.assertEqual(report(), json.loads(data.read_text()))


if __name__ == '__main__':
    unittest.main()
