from collections import Counter
from fractions import Fraction
import json
from math import gcd
from pathlib import Path
import unittest

from ancestry import by_depth, packing, predecessors, report


class AncestryTests(unittest.TestCase):
    def test_predecessors(self):
        for n in range(1, 203):
            edges = [(x, n % x, gcd(n, x)) for x in range(1, n+1)]
            generated = [(x, s, e) for s in range(n+1) for x, e in predecessors(n, s)]
            self.assertEqual(edges, sorted(generated))

    def test_deletion(self):
        for m in range(2, 161):
            for a in range(20, 101, 4):
                row = packing(a, 6*m, 5, 19, 3, 1, 1, 1)
                count = sum(1 for x in range(1, a)
                            if 6*m % x == 0 and gcd(x, a) == 1
                            and gcd(a-x, 5*7*11*13*17*19) > 1)
                self.assertEqual(count, row['eligible'])
                self.assertLessEqual(count, Fraction(row['bound']))

    def test_forward(self):
        for n in list(range(1, 103)) + [1009, 1024, 4320, 15120, 30030]:
            chains = Counter()
            for x in range(1, n+1):
                path = []
                while x:
                    path.append(gcd(n, x))
                    x = n % x
                chains[tuple(path)] += 1
            levels = by_depth(n)['levels']
            self.assertEqual(len(levels), max(map(len, chains)))
            for j, row in enumerate(levels, 1):
                counts = [v for path, v in chains.items() if len(path) == j]
                self.assertEqual(row, dict(starts=sum(counts), chains=len(counts)))

    def test_report(self):
        data = Path(__file__).resolve().parents[1] / 'data' / 'ancestry.json'
        rows = report()
        self.assertEqual(rows, json.loads(data.read_text()))
        self.assertTrue(any(Fraction(d['bound']) < d['divisors'] and all(d['encodings'])
                            for d in rows['packing']))


if __name__ == '__main__':
    unittest.main()
