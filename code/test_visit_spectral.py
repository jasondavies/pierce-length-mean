from cmath import exp, pi
from fractions import Fraction
from math import gcd, lcm
import unittest

from level_blocks import AncestorPolynomials
from odd_visit_weights import OddVisitWeights
from visit_average import average_weights
from visit_spectral import (alpha, correlation, marked_fourier, ramanujan,
                            valuation_weights)


class VisitSpectral(unittest.TestCase):
    def test_marked_fourier_against_complete_ancestor_periods(self):
        engine = AncestorPolynomials(8)
        for q in range(1, 9):
            for d in (1, 3, 5, 7, 9):
                values = marked_fourier(q, d)
                period = lcm(d, engine.moduli[q])
                literal = [[0j]*d for _ in values]
                for r in range(period):
                    polynomial = engine.count(q, r % engine.moduli[q])
                    for a in range(d):
                        phase = exp(-2j*pi*a*(r % d)/d)
                        for j, coefficient in enumerate(polynomial):
                            literal[j][a] += coefficient*phase/(q*2**j*period)
                for j, row in enumerate(values):
                    for a, value in enumerate(row):
                        self.assertLess(abs(value-literal[j][a]), 2e-12)

    def test_valuation_mass_against_full_weight_components(self):
        engine = OddVisitWeights(9)
        for q in range(1, 10):
            weights = valuation_weights(q, exact=True)
            sums = [0]*q.bit_length()
            period = engine.periods[q]
            for r in range(period):
                for v, count in enumerate(engine.terms(q, r)):
                    sums[v] += count
            self.assertEqual(weights, [Fraction(x, q*period) for x in sums])

    def test_mass_normalization_against_independent_average_algorithm(self):
        averages = average_weights(256)
        for q in (1, 2, 3, 8, 17, 32, 63, 128, 255, 256):
            weights = valuation_weights(q)
            self.assertAlmostEqual(sum(weights), averages[q]/q, places=13)
            self.assertLessEqual(sum(weights), 2-1/q+1e-14)

    def test_ramanujan_values_against_literal_characters(self):
        for d in range(1, 70, 2):
            for n in range(18):
                literal = sum(exp(2j*pi*a*n/d)
                              for a in range(d) if gcd(a, d) == 1)
                self.assertLess(abs(literal-ramanujan(d, n)), 3e-12)

    def test_local_euler_factor_for_prime_power_divisibility(self):
        for p in (3, 5, 7, 11):
            for h in range(7):
                exact = sum((alpha(p**a)**2*ramanujan(p**a, p**h)
                             for a in range(h+4)), Fraction())
                formula = 1+Fraction(p, (p+1)**2)-Fraction(1, p**h*(p+1))
                self.assertEqual(exact, formula)
                self.assertGreater(exact, 0)

    def test_diagonal_and_cross_terms_against_literal_spectral_energy(self):
        q, cutoff = 64, 31
        weights = valuation_weights(q, exact=True)
        expansion = correlation(cutoff, 0)*sum(w*w for w in weights)
        for v, weight in enumerate(weights):
            for u in range(v):
                expansion += 2*weight*weights[u]*correlation(cutoff, 2**(v-u)-1)
        literal = 0.0
        for d in range(1, cutoff+1, 2):
            for a in range(d):
                if gcd(a, d) == 1:
                    coefficient = float(alpha(d))*sum(
                        float(w)*exp(-2j*pi*a*pow(2**v, -1, d)/d)
                        for v, w in enumerate(weights))
                    literal += abs(coefficient)**2
        self.assertAlmostEqual(float(expansion), literal, places=12)


if __name__ == '__main__':
    unittest.main()
