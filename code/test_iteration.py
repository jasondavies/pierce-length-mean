from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from math import gcd, lcm, prod
from pathlib import Path
import unittest

from group_count import odd
from iteration import (constraint, crt, normalized_weights, report, state)
from reverse_coding import prefix


def divisors(n):
    return [d for d in range(1, n+1) if n % d == 0]


class Iteration(unittest.TestCase):
    def test_joint_residue_count_against_complete_period(self):
        compatible = incompatible = 0
        for m in range(1, 12):
            for n in range(1, 12):
                counts = Counter((x % m, x % n) for x in range(m*n))
                for a in range(m):
                    for b in range(n):
                        ans = crt(a, m, b, n)
                        if ans is None:
                            incompatible += 1
                            self.assertNotIn((a, b), counts)
                        else:
                            compatible += 1
                            x, modulus = ans
                            self.assertTrue(0 <= x < modulus)
                            self.assertEqual(modulus, lcm(m, n))
                            self.assertEqual((x % m, x % n), (a, b))
                            self.assertEqual(counts[a, b], gcd(m, n))
        self.assertGreater(min(compatible, incompatible), 0)

    def test_constraint_on_initial_residue(self):
        words = list(combinations(range(2, 10), 2))
        for true, alt in product(words, words):
            q = odd(prod(alt))
            goal = state(alt, 0, q)
            actual = [x for x in range(q) if state(true, x, q) == goal]
            pair = constraint(true, alt)
            expected = list(range(pair[0], q, pair[1])) if pair else []
            self.assertEqual(actual, expected)

    def test_two_intervening_digits_from_arbitrary_input(self):
        for modulus in (1, 3, 5, 7, 9, 15, 25, 27, 45, 63):
            ds = divisors(modulus)
            for initial in range(modulus):
                masses = Counter((1-b*(1-a*initial)) % modulus
                                 for a in range(modulus) for b in range(modulus))
                for x, count in masses.items():
                    self.assertLessEqual(count, modulus*sum((x-1) % d == 0 for d in ds))

    def test_adjacent_predecessor_divisor_elimination(self):
        # Two divisibility tests can share a prime. Check their partial sums
        # without replacing their joint distribution by independent residues.
        for d1, d2 in product((1, 3, 5, 9, 15), repeat=2):
            for x in range(lcm(d1, d2)):
                total = sum(Fraction(1, a*b) for a in range(4, 8) for b in range(8, 16)
                            if (1-a*x) % d1 == 0 and (1-b*(1-a*x)) % d2 == 0)
                self.assertLessEqual(total, (Fraction(1, d1)+Fraction(1, 4))*
                                     (Fraction(1, d2)+Fraction(1, 8)))

    def test_individual_edge_count(self):
        for n in (128, 256, 512):
            rows = Counter()
            for m in range(1, n+1):
                digit, r = divmod(n, m)
                if r:
                    rows[r, digit.bit_length(), digit & -digit] += 1
            for m in range(1, n+1):
                digit, r = divmod(n, m)
                if r:
                    cutoff = 1 << digit.bit_length()
                    bound = len(divisors(digit))*sum(d <= cutoff and d % 2
                                                     for d in divisors(m))
                    self.assertLessEqual(rows[r, digit.bit_length(), digit & -digit], bound)

    def test_all_stage_normalizers(self):
        for k in range(5, 10):
            n = 1 << k
            lo, hi = 3, 12
            rows = {}
            for x in range(1, n//lo+1):
                w, steps = prefix(n, x, hi)
                if steps[-1]:
                    rows.setdefault((steps[-1], len(w)), {})[w] = Fraction(odd(prod(w)), prod(w))
            for (r, size), weights in rows.items():
                total = sum(weights.values())
                self.assertEqual(normalized_weights(n, r, lo, hi, size),
                                 {w: mass/total for w, mass in weights.items()})

    def test_saved_finite_stages_and_simultaneous_examples(self):
        root = Path(__file__).resolve().parents[1]
        saved = json.loads((root/'data/iteration.json').read_text())
        self.assertEqual(report(), saved)
        self.assertEqual({row['gcd'] for row in saved['pairs']}, {1, 3, 17})
        for row in saved['pairs']:
            n = 1 << row['k']
            digits, chain = prefix(n, row['start'], 100)
            self.assertEqual(list(digits), row['true'])
            for j, key in enumerate(('first', 'second')):
                start = row['alternative_inputs'][j]
                for a in row[key]:
                    q, start = divmod(n, start)
                    self.assertEqual(a, q)
                self.assertEqual(start, chain[4*(j+1)])
                self.assertEqual(start, row['endpoints'][j])
            x, modulus = row['joint']
            self.assertEqual(row['start'] % modulus, n*x % modulus)
        for row in saved['stages']:
            cuts = row['cutoffs']
            den = 1 << row['k']
            counts = [0]*len(cuts)
            for x in range(1, den+1):
                last = prefix(den, x, den+1)[0][-1]
                i = sum(c <= last for c in cuts[1:])
                counts[i] += 1
            self.assertEqual(counts, row['terminal_by_stage_and_survivors'])


if __name__ == '__main__':
    unittest.main()
