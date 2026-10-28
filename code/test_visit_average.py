from fractions import Fraction
import unittest

from ancestor_averages import average_product
from dyadic import length
from odd_visit_weights import OddVisitWeights
from occupation_limit import limiting_profile
from visit_average import average_weights, baseline


class VisitAverage(unittest.TestCase):
    def test_truncated_probability_algorithm_against_exact_products(self):
        weights = average_weights(128)
        for q in range(1, 129):
            exact = sum((sum(average_product(q >> v)[:v+1])
                         for v in range(q.bit_length())), Fraction())
            self.assertAlmostEqual(weights[q], float(exact), places=10)
            self.assertGreaterEqual(weights[q]+1e-12, weights[q-1])
        for q in range(2, 128, 2):
            self.assertAlmostEqual(weights[q], weights[q+1], places=10)

    def test_signed_discrepancy_against_forward_lengths(self):
        weights = average_weights(128)
        for k in range(2, 8):
            n = 1 << k
            engine = OddVisitWeights(n//3)
            discrepancy = 0.0
            for mu in range(3, n, 2):
                q = n//mu
                r = mu*pow(n, -1, engine.periods[q]) % engine.periods[q]
                discrepancy += engine.weight(q, r)-weights[q]
            actual = sum(length(k, b) for b in range(1, n+1))/n
            self.assertAlmostEqual(actual-baseline(k, weights), discrepancy/n,
                                   places=12)

    def test_continuum_identity_against_independent_profile(self):
        weights = average_weights(128)
        profile = limiting_profile(7, exact=True)
        for k in range(1, 8):
            actual = sum(weights[q]/(2*q*(q+1)) for q in range(1, 1 << k))
            self.assertAlmostEqual(actual, float(sum(profile[1:k+1])), places=12)


if __name__ == '__main__':
    unittest.main()
