from fractions import Fraction
from math import lcm
import unittest

from odd_visit_weights import OddVisitWeights
from residue_profile import limiting_profile, profile_at_one, second_moment, stationary_profile
from visit_mod_three import conditional_weights


class ResidueProfiles(unittest.TestCase):
    def test_stationary_vector_against_literal_affine_transitions(self):
        for modulus in (1, 3, 5, 7, 9, 15, 21, 25, 27, 45, 63, 105):
            h = stationary_profile(modulus)
            result = [Fraction()]*modulus
            for a in range(modulus):
                for r in range(modulus):
                    result[(1-a*r) % modulus] += h[r]/modulus
            self.assertEqual(result, h)
            self.assertEqual(sum(h), modulus)

    def test_second_moment_against_full_orbit_enumeration(self):
        for modulus in (1, 3, 5, 7, 9, 15, 21, 25, 27, 35, 45, 63, 105, 135, 315):
            h = limiting_profile(modulus)
            self.assertEqual(sum(h), modulus)
            self.assertEqual(sum(x*x for x in h)/modulus, second_moment(modulus))
            self.assertEqual(h[1 % modulus], profile_at_one(modulus))
            for r in range(modulus):
                self.assertEqual(h[r], h[2*r % modulus])

    def test_conditional_expectations_include_prime_power_refinement(self):
        for smaller, larger in ((1, 9), (3, 9), (3, 15), (7, 21), (9, 63),
                                (15, 45), (15, 105), (35, 315), (63, 315)):
            small = limiting_profile(smaller)
            large = limiting_profile(larger)
            for r in range(smaller):
                self.assertEqual(sum(large[r::smaller])/(larger//smaller), small[r])
            self.assertLessEqual(second_moment(smaller), second_moment(larger))

    def test_conditional_weights_against_complete_ancestor_residue_counts(self):
        engine = OddVisitWeights(10)
        for modulus in (1, 5, 7, 9, 15, 25, 27):
            values = conditional_weights(10, modulus)
            for q in range(1, 11):
                period = lcm(modulus, engine.periods[q])
                sums = [0]*modulus
                for r in range(period):
                    sums[r % modulus] += engine.weight(q, r)
                for r in range(modulus):
                    self.assertAlmostEqual(values[r][q],
                                           float(Fraction(sums[r], period//modulus)),
                                           places=10)

    def test_known_mod_three_and_mod_seven_limits(self):
        self.assertEqual(limiting_profile(3),
                         [Fraction(3, 4), Fraction(9, 8), Fraction(9, 8)])
        seven = limiting_profile(7)
        for r in range(7):
            self.assertEqual(seven[r], Fraction(7, 6) if r in (1, 2, 4)
                             else Fraction(7, 8))
        self.assertGreater(second_moment(63), second_moment(21))

    def test_exceptional_value_is_monotone_under_divisibility(self):
        for smaller in range(1, 101, 2):
            for factor in (3, 5, 7, 9):
                self.assertGreaterEqual(profile_at_one(smaller*factor),
                                        profile_at_one(smaller))

    def test_terminal_diagonal_against_forward_terminal_basins(self):
        for k in range(1, 9):
            n = 1 << k
            basins = [0]*(k+1)
            for b in range(1, n+1):
                state = b
                while n % state:
                    state = n % state
                basins[state.bit_length()-1] += 1
            engine = OddVisitWeights(n)
            residue = pow(n, -1, engine.periods[n])
            self.assertEqual(engine.terms(n, residue),
                             tuple(2*b for b in basins[:-1])+(1,))
            self.assertEqual(engine.weight(n, residue), 2*n-1)


if __name__ == '__main__':
    unittest.main()
