import json
from math import gcd
from pathlib import Path
import unittest

from descent import ancestors, decompose, exact, levels, qualifies, report
from tuned_samples import tuned


class DescentTests(unittest.TestCase):
    def test_occurrences(self):
        for n in range(1, 201):
            visited = [set() for _ in range(n+1)]
            paths = []
            for m in range(1, n+1):
                x, path = m, []
                while x:
                    visited[x].add(m)
                    path.append(x)
                    x = n % x
                paths.append(path)
            w = ancestors(n)
            self.assertEqual(list(w[1:]), list(map(len, visited[1:])))
            for d in (1, 2, 4):
                b = levels(n, w, d)
                for x in range(1, n+1):
                    v = (n*(x//gcd(x, n)))**d
                    self.assertLessEqual((1 << b[x])*w[x]**d, v)
                    self.assertLess(v, (2 << b[x])*w[x]**d)
                totals = exact(n, d, 1)
                self.assertEqual(totals['sum_length'], sum(map(len, paths)))
                self.assertEqual(totals['sum_levels'],
                                 sum(len({b[x] for x in path}) for path in paths))
                for path in paths:
                    for r in (1, 2, 3):
                        misses = 0
                        for i, x in enumerate(path):
                            if not qualifies(n, w, x, r, d):
                                misses += 1
                                if i+r < len(path):
                                    self.assertGreater(b[x], b[path[i+r]])
                            else:
                                s = path[i+r]
                                self.assertLessEqual(visited[x], visited[s])
                        self.assertLessEqual(misses, r*len({b[x] for x in path}))

    def test_chains(self):
        for n in (1, 72, 799, 3457, 8192, tuned(6)):
            w = ancestors(n)
            for d in (1, 2, 3):
                b = levels(n, w, d)
                seen = set()
                for x, s, k, mass in decompose(n, w, b):
                    y, weight = x, 0
                    for _ in range(k):
                        self.assertNotIn(y, seen)
                        seen.add(y)
                        weight += w[y]
                        self.assertEqual(b[y], b[x])
                        self.assertEqual(gcd(y, n), gcd(x, n))
                        y = n % y
                    self.assertEqual(y, n % s)
                    self.assertEqual(weight, mass)
                    self.assertLess(b[y], b[x])
                self.assertEqual(len(seen), n)

    def test_termination(self):
        for n in range(1, 164):
            for m in range(1, n+1):
                for cut in (2, 4, 8, 11, 16):
                    x, g = m, 1
                    while x and n//x < cut:
                        q, x = divmod(n, x)
                        g = gcd(n, g*q)
                    a = gcd(n, x)
                    self.assertEqual(a, gcd(n, g*m))
                    if x:
                        self.assertEqual(a % g, 0)
                        while x:
                            last, x = divmod(n, x)
                        self.assertEqual((n//g) % last, 0)

    def test_report(self):
        data = Path(__file__).resolve().parents[1] / 'data' / 'descent.json'
        self.assertEqual(report(), json.loads(data.read_text()))


if __name__ == '__main__':
    unittest.main()
