from collections import Counter
from fractions import Fraction as Q
import json
from math import gcd, prod
from pathlib import Path
import unittest

from remaining import calculate, real_stop, report, trajectory
from universal import divide
from windows import subsets


class RemainingTests(unittest.TestCase):
    def test_partition(self):
        for bound in (1, 2, 4, 7, 42, 1000):
            for cutoff in (2, 4, 9, 12):
                grouped = Counter()
                for full in subsets(1, cutoff):
                    size = next((i for i in range(1, len(full)+1) if prod(full[:i]) > bound),
                                len(full))
                    grouped[full[:size]] += Q(1, cutoff*prod(full))
                self.assertEqual(real_stop(bound, cutoff), grouped)

    def test_stopping(self):
        for n in range(1, 200):
            for x in range(1, n+1):
                for b in (1, 15, 40):
                    word, z = trajectory(n, x, b, 20)
                    whole, _, _ = divide(n, x, 20)
                    self.assertEqual(word, whole[:len(word)])
                    self.assertTrue(prod(word) > b or word == whole)
                    self.assertLessEqual(prod(word[:-1]), b)
                    self.assertEqual(gcd(n, x*prod(word)), gcd(n, z))

    def test_negative_moment(self):
        for n in (2, 8, 21, 104, 144, 5040, 5041):
            result = calculate(n, 15, 11)
            self.assertLessEqual(Q(result['p_one_grid']), Q(result['reciprocal_grid']))
            self.assertLessEqual(Q(result['p_one_real']), Q(result['reciprocal_real']))
            self.assertLessEqual(Q(result['max_count_error']), 2)
            self.assertLessEqual(Q(result['reciprocal_grid']), 1)

    def test_report(self):
        data = Path(__file__).resolve().parents[1] / 'data' / 'remaining.json'
        self.assertEqual(report(), json.loads(data.read_text()))


if __name__ == '__main__':
    unittest.main()
