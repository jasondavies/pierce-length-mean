from fractions import Fraction
from math import lcm
import unittest

from odd_visit_weights import OddVisitWeights
from visit_average import average_weights
from visit_mod_three import conditional_weights


class ModThreeVisits(unittest.TestCase):
    def test_conditional_means_against_complete_residue_enumeration(self):
        weights = conditional_weights(12)
        engine = OddVisitWeights(12)
        for q in range(1, 13):
            period = lcm(3, engine.periods[q])
            sums = [0]*3
            for r in range(period):
                sums[r % 3] += engine.weight(q, r)
            for r in range(3):
                exact = Fraction(sums[r], period//3)
                self.assertAlmostEqual(weights[r][q], float(exact), places=11)

    def test_average_recovers_scalar_and_conditional_monotonicity(self):
        weights = conditional_weights(1024)
        scalar = average_weights(1024)
        for q in range(1, 1025):
            self.assertAlmostEqual(sum(weights[r][q] for r in range(3))/3,
                                   scalar[q], places=9)
            for r in range(3):
                self.assertGreaterEqual(weights[r][q]+1e-10, weights[r][q-1])


if __name__ == '__main__':
    unittest.main()
