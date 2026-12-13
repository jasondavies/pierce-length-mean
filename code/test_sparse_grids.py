from itertools import product
import json
from math import gcd
from pathlib import Path
import unittest

from average import unroll
from sparse_grids import lattice_image, report, slow_triples


class SparseGridTests(unittest.TestCase):
    def test_exhaustion(self):
        for a, t in ((4, 4), (16, 5), (32, 6)):
            for n in range(2*a, 32*a):
                runs = []
                for x in range(a, 2*a):
                    q, xs = unroll(n, x, 3)
                    if len(q) == 3 and max(r-s for r, s in zip(xs, xs[1:]))*t <= a:
                        runs.append(x)
                self.assertEqual(sorted(x for x, _ in slow_triples(n, a, t)), runs)

    def test_lattice(self):
        for q, e in product(range(1, 17), range(1, 20)):
            a, b = lattice_image(q, e, 1, 0)
            c, d = lattice_image(q, e, 0, 1)
            self.assertEqual(a*d-b*c, e)
            for h, z in product(range(-14, 15), repeat=2):
                r, rem = divmod((q+1)*z+q*h, e)
                if not rem:
                    self.assertEqual(lattice_image(q, e, r, z+h), (z, h))
                    self.assertEqual(gcd(z, h), gcd(r*e, z+h))

    def test_arbitrary_factors(self):
        for e, d in product(range(1, 33), repeat=2):
            for m in range(1, 60):
                self.assertEqual(d*m % e == 0, m % (e//gcd(e, d)) == 0)

    def test_report(self):
        data = Path(__file__).resolve().parents[1] / 'data' / 'sparse_grids.json'
        result = report()
        self.assertEqual(result, json.loads(data.read_text()))
        self.assertTrue(any(g['pairs_equal_q2'] and g['pairs_different_q2']
                            for g in result['grids']))


if __name__ == '__main__':
    unittest.main()
