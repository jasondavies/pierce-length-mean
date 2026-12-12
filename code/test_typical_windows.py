from fractions import Fraction as Q
from itertools import combinations, product
import json
from math import gcd, lcm, prod
from pathlib import Path
import unittest

from group_count import guard, odd
from typical_windows import (compare_kernels, contrast_moment, joint, report,
                             rough_tree, suffix_labels, switching)
from windows import density, period_phase, subsets


class TypicalWindows(unittest.TestCase):
    def test_triple_period_on_short_words(self):
        words = list(subsets(3, 7))
        for group in product(words, repeat=3):
            period = lcm(*(period_phase(w)[0] for w in group))
            direct = sum(prod(density(w, x) for w in group) for x in range(period))
            self.assertEqual(direct, period*joint(group))

    def test_all_three_labels(self):
        table = compare_kernels(5, 11, 3)
        self.assertGreater(table['counts']['three_at_one_label'], 0)
        self.assertGreater(table['counts']['unaligned_changed'], 0)
        self.assertGreater(table['counts']['unaligned_same'], 0)
        examples = [
            ((5, 6, 11), (10, 11), (15, 17)),
            ((5, 7, 11), (10, 11), (15, 11)),
            ((5, 7, 11), (10, 11), (15, 17)),
            ((5, 11), (10, 11), (15, 11)),
        ]
        self.assertEqual([rough_tree(t, 3) for t in examples],
                         [11, 11*11*5, 11, 11*11*25])

    def test_intervening_interval(self):
        # A large prime of the last digit below A can match a test digit.
        # A nonempty intervening interval blocks every earlier label.
        self.assertEqual(rough_tree(((5,), (10,), (15,)), 3), 25)
        self.assertEqual(rough_tree(((5, 7), (10,), (15,)), 3), 5)
        self.assertEqual(rough_tree(((5, 7), (10,), (14,)), 3), 7)
        for prior in subsets(2, 8):
            for tail in [(8,), (9, 10), (10, 11)]:
                for r in [(12,), (13, 14), (14, 15)]:
                    full = (prior+tail, r, (21,))
                    recent = (tail, r, (21,))
                    self.assertEqual(rough_tree(full, 3), rough_tree(recent, 3))

    def test_repeated_shared_positions(self):
        words = [(5, 10, 15), (5, 7, 11), (7, 14, 21), (10, 15), (5, 10)]
        for triple in product(words, repeat=3):
            if not all(guard(w, 3) for w in triple[1:]):
                continue
            labels = suffix_labels(triple, 3)
            self.assertEqual(rough_tree(triple, 3),
                             prod(p**(n-1) for (p, _), n in labels.items()))

    def test_external_congruence_change(self):
        # Check the split a, b, b and the additional common digit t.
        for a, b in combinations(range(3, 19), 2):
            for d in (1, 3, 5, 9, 15, 27, 45):
                u = a//gcd(a, b)
                v = b//gcd(a, b)
                if gcd(d, v) != 1:
                    continue
                m = odd(u)*d
                for z in range(0, 32):
                    g = gcd(v*z, m)
                    if (v-u) % g == 0:
                        self.assertLessEqual(g, gcd(d, v-u))
                    for t in (2, 3, 5, 11):
                        y = 1-t*z
                        cond = y % odd(u) == 0 and (v*y-u) % m == 0
                        self.assertEqual(cond, (v*t*z+u-v) % m == 0)

    def test_three_word_contrast(self):
        self.assertEqual(contrast_moment(2, 4, 6, 8, 3)['square'], '81/896')
        self.assertEqual(contrast_moment(2, 4, 4, 8, 3)['square'], '0')
        self.assertGreater(Q(contrast_moment(3, 5, 6, 9, 5)['square']), 0)

    def test_disjoint_and_overlapping_choices(self):
        bounds = (2, 3, 5, 6, 7, 8, 10, 11)
        plain = switching(11, bounds, Q(0))
        mixed = switching(11, bounds, Q(3, 4))
        jump = switching(11, bounds, Q(1000))
        self.assertEqual(plain['used_triple'], 0)
        self.assertGreater(mixed['used_both'], 0)
        self.assertLess(mixed['used_both'], mixed['nonterminal'])
        self.assertEqual(jump['used_triple'], jump['nonterminal'])
        for row in (plain, mixed, jump):
            self.assertLessEqual(Q(row['max_total_weight']), 1)

    def test_saved_report(self):
        path = Path(__file__).resolve().parents[1]/'data'/'typical_windows.json'
        self.assertEqual(json.loads(path.read_text()), report())


if __name__ == '__main__':
    unittest.main()
