"""Independent checks of the finite ancestor calculation and block entrance law."""
from collections import Counter
import csv
import json
from fractions import Fraction
from pathlib import Path
import unittest

from level_blocks import AncestorPolynomials, block_length, cumulative_rows, entry_counterexamples


def direct_forest(level, max_exponent=None):
    result = Counter()
    for mu in range(3, 1 << level, 2):
        length = block_length(level, mu)
        stack = [(level, mu)]
        while stack:
            h, numerator = stack.pop()
            result[h, length] += 1
            n = 1 << h
            for a in range(1, n//numerator):
                if h == level and a % 2:
                    continue
                v = (a & -a).bit_length()-1
                u = a >> v
                if (n-numerator) % u == 0:
                    parent = (n-numerator)//u
                    parent_n = 1 << (h+v)
                    assert divmod(parent_n, parent) == (a, (1 << v)*numerator)
                    if max_exponent is None or h+v <= max_exponent:
                        stack.append((h+v, parent))
    return result


def grid_blocks(k):
    """Enumerate complete trajectories, without the inverse graph or residues."""
    n = 1 << k
    result = Counter()
    for b in range(1, n+1):
        current = Counter()
        m = b
        while m:
            q, r = divmod(n, m)
            if r:
                v = (m & -m).bit_length()-1
                current[k-v] += 1
            m = r
        for level, length in current.items():
            result[level, length] += 1
    return result


class LevelBlocks(unittest.TestCase):
    def test_modular_ancestors_against_integer_forest(self):
        for level in range(2, 9):
            engine = AncestorPolynomials((1 << level)//3)
            self.assertEqual(engine.entrance_law(level), direct_forest(level))

    def test_entrance_laws_against_full_grids(self):
        laws = {level: AncestorPolynomials((1 << level)//3).entrance_law(level)
                for level in range(2, 11)}
        for k in range(2, 11):
            expected = grid_blocks(k)
            for level in range(2, k+1):
                observed = Counter()
                for (h, length), count in laws[level].items():
                    if h <= k:
                        observed[length] += count
                self.assertEqual(observed, Counter({j: c for (h, j), c in expected.items()
                                                    if h == level}))

    def test_conditioned_monotonicity_counterexamples(self):
        root = Path(__file__).resolve().parents[1]
        saved = json.loads((root/'data/level_block_counterexamples.json').read_text())
        actual = json.loads(json.dumps(entry_counterexamples()))
        self.assertEqual(saved, actual)
        for key in ('odd_input_mean_increase', 'odd_input_cdf_decrease'):
            for row in actual[key]['rows']:
                level, k = row['level'], row['original_exponent']
                law = AncestorPolynomials((1 << level)//3).entrance_law(level)
                histogram = {str(j): n for (h, j), n in law.items() if h == k}
                self.assertEqual(histogram, row['histogram'])
        self.assertEqual(Fraction(**actual['odd_input_mean_increase']['increase']), Fraction(205, 48443))
        self.assertEqual(Fraction(**actual['odd_input_cdf_decrease']['decrease']), Fraction(18, 1643))
        rows = actual['unconditioned_mean_comparison']
        self.assertGreater(Fraction(**rows[0]['mean']), Fraction(**rows[1]['mean']))

    def test_level_twelve_initial_coefficients(self):
        root = Path(__file__).resolve().parents[1]
        with (root/'data/level_blocks.csv').open() as stream:
            saved = [r for r in csv.DictReader(stream)
                     if int(r['level']) == 12 and int(r['original_exponent']) <= 18]
        direct = direct_forest(12, max_exponent=18)
        generated = [{key: str(value) for key, value in row.items()}
                     for row in cumulative_rows(12, direct)]
        self.assertEqual(saved, generated)

    def test_committed_all_exponent_checks(self):
        root = Path(__file__).resolve().parents[1]
        with (root/'data/level_blocks.csv').open() as stream:
            rows = list(csv.DictReader(stream))
        previous_mean = {}
        for row in rows:
            mean = Fraction(int(row['nonterminal_visits']), int(row['entries']))
            self.assertEqual(Fraction(row['conditional_mean']), mean)
            self.assertLessEqual(mean, Fraction(4430, 2047))
            self.assertEqual(row['dominated_by_initial_block'], '1')
            level = int(row['level'])
            if level in previous_mean:
                self.assertLessEqual(mean, previous_mean[level])
            previous_mean[level] = mean
        for level in range(2, 9):
            law = direct_forest(level)
            saved = [row for row in rows if int(row['level']) == level]
            generated = [{key: str(value) for key, value in row.items()}
                         for row in cumulative_rows(level, law)]
            self.assertEqual(saved, generated)
        final = {int(row['level']): int(row['original_exponent']) for row in rows}
        self.assertEqual(final, {2: 2, 3: 3, 4: 7, 5: 11, 6: 19,
                                 7: 29, 8: 41, 9: 55, 10: 82, 11: 101, 12: 141})


if __name__ == '__main__':
    unittest.main()
