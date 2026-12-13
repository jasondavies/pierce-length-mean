from fractions import Fraction
from math import lcm
import unittest

from odd_visit_weights import OddVisitWeights
from visit_average import average_weights
from visit_mod_three import baseline_correction, conditional_weights, correction_limit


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
            self.assertLessEqual(scalar[q], 2*q-1+1e-10)
            self.assertAlmostEqual(sum(weights[r][q] for r in range(3))/3,
                                   scalar[q], places=9)
            for r in range(3):
                self.assertGreaterEqual(weights[r][q]+1e-10, weights[r][q-1])

    def test_baseline_correction_against_exact_residue_enumeration(self):
        engine = OddVisitWeights(10)
        exact = {}
        for q in range(1, 11):
            period = lcm(3, engine.periods[q])
            sums = [0]*3
            for r in range(period):
                sums[r % 3] += engine.weight(q, r)
            exact[q] = [Fraction(s, period//3) for s in sums]
        weights = conditional_weights(10)
        for k in range(1, 6):
            n = 1 << k
            for first in range(3, n+2, 2):
                value = sum((exact[n//mu][mu*pow(n, -1, 3) % 3]
                             -sum(exact[n//mu])/3
                             for mu in range(first, n, 2)), Fraction())/n
                self.assertAlmostEqual(baseline_correction(k, weights, first),
                                       float(value), places=12)

    def test_uniform_tail_bound(self):
        weights = conditional_weights(512//3)
        constant = max(sum(weights[r][q] for r in range(3))/(3*q)
                       for q in range(1, len(weights[0])))
        for k in range(2, 10):
            for first in range(3, (1 << k)+2, 2):
                self.assertLessEqual(abs(baseline_correction(k, weights, first)),
                                     2*constant/first+1e-12)

    def test_general_odd_modulus_bound_with_exact_averages(self):
        engine = OddVisitWeights(10)
        for modulus in (1, 3, 5, 9, 15):
            exact = {}
            scalar = {}
            for q in range(1, 11):
                period = lcm(modulus, engine.periods[q])
                sums = [0]*modulus
                for r in range(period):
                    sums[r % modulus] += engine.weight(q, r)
                exact[q] = [Fraction(s, period//modulus) for s in sums]
                scalar[q] = Fraction(sum(sums), period)
            for k in range(2, 6):
                n = 1 << k
                inverse = pow(n, -1, modulus)
                for first in range(3, n, 2):
                    tail = sum((exact[n//mu][mu*inverse % modulus]-scalar[n//mu]
                                for mu in range(first, n, 2)), Fraction())/n
                    self.assertLessEqual(abs(tail),
                                         (modulus-1)*scalar[n//first]/n)

    def test_constant_against_ordered_harmonic_series(self):
        from math import fsum, log
        cutoff = 30001
        finite = fsum((1-3*(mu % 3 == 0))/mu
                      for mu in range(3, cutoff, 2))/(4*(1+log(2)))
        # The periodic numerator has partial sums bounded by 2.
        self.assertLess(abs(finite-correction_limit()),
                        2/cutoff/(4*(1+log(2))))


if __name__ == '__main__':
    unittest.main()
