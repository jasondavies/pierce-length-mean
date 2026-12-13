from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from math import gcd, lcm, prod
from pathlib import Path
import unittest

from reciprocals import crt, determinant, fibers, phase, report
from windows import subsets


def forward(n, word, x):
    for a in word:
        x = n-a*x
    return x


class ReciprocalsTests(unittest.TestCase):
    def test_crt(self):
        words = tuple(subsets(1, 6))
        for v, w in product(words, repeat=2):
            mod = lcm(prod(v), prod(w))
            for n, shift in ((13, 0), (18, 3), (32, -5), (210, 1)):
                residues = [x for x in range(mod)
                            if (x-forward(n, v, 0)) % prod(v) == 0
                            and (x+shift-forward(n, w, 0)) % prod(w) == 0]
                result = crt(n, v, w, shift)
                self.assertEqual(result, (residues[0], mod) if residues else None)
                self.assertLessEqual(len(residues), 1)
                if v:
                    y = F(7, 13)
                    expect = F(-3*(residues[0]-y), mod) % 1 if residues else None
                    self.assertEqual(phase(n, v, w, shift, -3, y), expect)

    def test_determinant(self):
        points = [(prod(w), forward(1, w, 0)) for w in subsets(1, 7)]
        for t in range(-4, 5):
            for pair in points:
                x, y = pair
                line = [(p, q) for p, q in points if q == t*(p-x)+y]
                for a, b in product(line, repeat=2):
                    self.assertEqual(determinant((pair, a, b)), 0)

    def test_fibers(self):
        for n, d, g in ((18, 289, 6), (8, 1024, 4), (9, 3009, 4), (12, 2203, 1)):
            for slope in (-2, 0, 1, 9):
                row = fibers(n, d, g, 11, slope)
                direct = Counter()
                for v in subsets(1, 11):
                    b, rem = divmod(prod(v), g)
                    if not rem and gcd(b, d) == 1:
                        direct[(forward(n, v, 0)+b*slope) % d] += 1
                self.assertEqual(sum(direct.values()), row['inputs'])
                self.assertEqual(max(direct.values()), row['max_fiber'])

    def test_report(self):
        data = Path(__file__).resolve().parents[1] / 'data' / 'reciprocals.json'
        self.assertEqual(report(), json.loads(data.read_text()))


if __name__ == '__main__':
    unittest.main()
