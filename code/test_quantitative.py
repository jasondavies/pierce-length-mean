from fractions import Fraction as Q
from itertools import product
import json
from math import lcm, prod
from pathlib import Path
import unittest

from quantitative import (conditional_classes, image, intersection, kernel_input,
                          moment_backward, moment_forward, pullback, report)
from windows import density, period_phase, subsets


class QuantitativeTests(unittest.TestCase):
    def test_intersection(self):
        self.assertIsNone(intersection(None, (0, 1)))
        for a, b in product(range(1, 12), repeat=2):
            for x, y in product(range(a), range(b)):
                actual = intersection((x, a), (y, b))
                residues = [z for z in range(x, lcm(a, b), a) if z % b == y]
                self.assertEqual(actual, (residues[0], lcm(a, b)) if residues else None)

    def test_pullback(self):
        for w, m in product(subsets(2, 7), range(1, 21)):
            for y in range(m):
                cond = pullback(w, y, m)
                expected = [x for x in range(m) if image(w, x) % m == y]
                self.assertEqual(expected, list(range(cond[0], m, cond[1])) if cond else [])

    def test_kernel_by_averaging(self):
        words = list(subsets(3, 6))
        for prior in ((0, 1), (1, 3), (4, 5), (5, 9), (7, 15)):
            x, d = prior
            for u, a, b in product(words, repeat=3):
                m = lcm(d, period_phase(a)[0], period_phase(b)[0])
                direct = sum(prod(density(v, image(u, z)) for v in (a, b))
                             for z in range(x, m, d))
                self.assertEqual(kernel_input(prior, u, (a, b)), Q(d*direct, m))

    def test_conditional_factor(self):
        table = conditional_classes(5, 9, 3, (1, 5))
        self.assertNotIn('free_aligned_changed', table['counts'])
        self.assertGreater(table['counts']['fixed_aligned_changed'], 0)
        self.assertGreater(table['counts']['free_different_changed'], 0)
        self.assertEqual(sum(table['counts'].values()), table['triples'])

    def test_reset_can_change_joint_square(self):
        stages = [(2, 2, 4, 5), (5, 5, 6, 8), (8, 8, 10, 11)]
        prior = (0, 3)
        m, successive = moment_forward(prior, stages)
        self.assertEqual(m, 5*7*9)
        self.assertEqual(successive, moment_backward(prior, stages))
        self.assertTrue(all(v > 0 for v in successive))
        independent = prod(moment_forward(prior, [s])[1][-1] for s in stages)
        self.assertNotEqual(successive[-1], independent)

    def test_zero_contrast(self):
        stages = [(2, 3, 3, 6), (6, 7, 8, 10)]
        self.assertEqual(moment_forward((0, 1), stages)[1], [0, 0])
        self.assertEqual(moment_backward((0, 1), stages), [0, 0])

    def test_saved_report(self):
        path = Path(__file__).resolve().parents[1]/'data'/'quantitative.json'
        generated = report()
        self.assertEqual(json.loads(path.read_text()), json.loads(json.dumps(generated)))
        for row in generated['signed']:
            self.assertNotEqual(row['successive_moments'][-1], row['product_with_reset'])


if __name__ == '__main__':
    unittest.main()
