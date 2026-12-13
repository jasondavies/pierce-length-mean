from fractions import Fraction as Q
from itertools import product
import json
from math import gcd
from pathlib import Path
import unittest

from multiples import formal, pairs, report
from reverse_coding import affine
from windows import subsets


class MultiplesTests(unittest.TestCase):
    def test_signed_inverse(self):
        for v in subsets(1, 9):
            p, c = affine(v)
            for a in range(-10, 11):
                for z in range(-28, 29):
                    result = formal(a, z, v)
                    self.assertEqual(result is None, (z-a*c) % p != 0)
                    if result is not None:
                        x, free = result
                        self.assertEqual(a*c + (-1)**len(v)*p*x, z)
                        if a or z:
                            self.assertLessEqual(free, 1)

    def test_close(self):
        for e, k, r, h in ((2, 5, 12, 5), (3, Q(7, 2), 18, 3), (5, Q(2, 3), 7, 6)):
            data = pairs(e, k, r, h, 10)
            points = []
            for v in subsets(1, 10):
                p, c = affine(v)
                if r <= p < 2*r:
                    points.extend((k*Q(e*j, p), -Q(e*j*c, p)) for j in range(h, 2*h))
            total = sum(abs(a-b) <= 1 and k*abs(x-y-round(x-y)) <= 1
                        for (a, x), (b, y) in product(points, repeat=2))
            self.assertEqual(total, data['equal_first'] + data['near_first'])

    def test_coprime_scale(self):
        for e in range(1, 31):
            for k in range(1, 12):
                for t in range(1, 35):
                    g = gcd(e, t)
                    a = t//g
                    direct = [e*j//t for j in range(k, 2*k) if e*j % t == 0]
                    scaled = [(e//g)*j for j in range((k+a-1)//a, (2*k+a-1)//a)]
                    self.assertEqual(direct, scaled)

    def test_report(self):
        data = Path(__file__).resolve().parents[1] / 'data' / 'multiples.json'
        self.assertEqual(report(), json.loads(data.read_text()))


if __name__ == '__main__':
    unittest.main()
