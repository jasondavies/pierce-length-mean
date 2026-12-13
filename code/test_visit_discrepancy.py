from collections import Counter
import unittest

from dyadic import length
from visit_average import average_weights, baseline
from visit_discrepancy import odd_visit_counts, rows


class ActualVisitDiscrepancy(unittest.TestCase):
    def test_inverse_flow_against_all_forward_trajectories(self):
        for k in range(1, 10):
            n = 1 << k
            expected = Counter()
            for b in range(1, n+1):
                m = b
                seen = set()
                while m:
                    mu = m//(m & -m)
                    self.assertNotIn(mu, seen)
                    seen.add(mu)
                    expected[mu] += 1
                    m = n % m
            actual = odd_visit_counts(k)
            self.assertEqual(list(actual), [expected[mu] for mu in range(1, n, 2)])
            self.assertEqual(sum(actual), sum(length(k, b) for b in range(1, n+1)))

    def test_discrepancy_identity_and_triangle_inequality(self):
        weights = average_weights(128)
        for row in rows(7):
            self.assertAlmostEqual(row['signed_discrepancy'],
                                   row['actual_mean']-baseline(row['k'], weights),
                                   places=12)
            self.assertGreaterEqual(row['absolute_discrepancy']+1e-12,
                                    abs(row['signed_discrepancy']))


if __name__ == '__main__':
    unittest.main()
