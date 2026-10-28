"""Check graph sweeps against literal paths and previous inverse certificates."""
import csv
import io
import json
from fractions import Fraction
from pathlib import Path
import subprocess
import tempfile
import unittest

from block_tail_report import mean, metric_mean_bounds, read_histograms, report, tail
from test_level_blocks import grid_blocks

ROOT = Path(__file__).resolve().parents[1]


class BlockTailCounts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory()
        cls.program = str(Path(cls.temp.name)/'block_tail_counts')
        subprocess.run(['cc', '-O2', '-Wall', '-Wextra', '-Werror',
                        str(ROOT/'code/block_tail_counts.c'), '-o', cls.program], check=True)
        with (ROOT/'data/block_tail_counts.csv').open() as stream:
            cls.saved = read_histograms(stream)

    @classmethod
    def tearDownClass(cls):
        cls.temp.cleanup()

    def run_counts(self, *args):
        result = subprocess.run([self.program, *map(str, args)], check=True,
                                capture_output=True, text=True)
        return read_histograms(io.StringIO(result.stdout))

    def test_full_sweeps_against_literal_paths(self):
        actual = self.run_counts('--max', 10)
        for k in range(2, 11):
            direct = grid_blocks(k)
            for level in range(2, k+1):
                expected = {j: direct[level, j] for j in range(1, max(actual[k, level])+1)}
                self.assertEqual(actual[k, level], expected)
                self.assertEqual(actual[k, level], self.saved[k, level])
                self.assertEqual(self.run_counts('--direct', k, level), {(k, level): expected})

    def test_prior_inverse_and_mean_counts(self):
        with (ROOT/'data/level_blocks.csv').open() as stream:
            for row in csv.DictReader(stream):
                key = int(row['original_exponent']), int(row['level'])
                if key in self.saved:
                    hist = self.saved[key]
                    self.assertEqual(sum(hist.values()), int(row['entries']))
                    self.assertEqual(sum(j*n for j, n in hist.items()), int(row['nonterminal_visits']))
        with (ROOT/'data/exact.csv').open() as stream:
            for row in csv.DictReader(stream):
                k = int(row['k'])
                if k < 2:
                    continue
                length_sum = (1 << k)+sum(j*n for (h, _), hist in self.saved.items()
                                         if h == k for j, n in hist.items())
                self.assertEqual(length_sum, int(row['total']))

    def test_saved_counterexamples_and_finite_scope(self):
        generated = json.loads(json.dumps(report(self.saved)))
        saved = json.loads((ROOT/'data/block_tail_counterexamples.json').read_text())
        self.assertEqual(generated, saved)
        self.assertEqual(generated['level_pairs'], 435)
        self.assertTrue(generated['all_means_at_most_three'])
        self.assertEqual(generated['full_grid_mean_increases'], [])
        self.assertGreater(2*tail(self.saved[23, 17], 4), tail(self.saved[23, 17], 3))
        self.assertGreater(2*tail(self.saved[27, 27], 8), tail(self.saved[27, 27], 7))
        self.assertGreater(Fraction(tail(self.saved[28, 27], 6), sum(self.saved[28, 27].values())),
                           Fraction(tail(self.saved[27, 27], 6), sum(self.saved[27, 27].values())))
        lower, upper = metric_mean_bounds()
        # Disjoint accuracy check using a much longer reciprocal-square sum.
        other_lower, other_upper = metric_mean_bounds(1000)
        self.assertLess(lower, other_lower)
        self.assertLess(other_upper, upper)
        self.assertLess(upper, Fraction(1117, 500))
        self.assertLess(Fraction(1117, 500), mean(self.saved[27, 27]))

    def test_literal_counterexamples(self):
        # Constant-memory enumeration independent of the graph sweep.
        for k, level in ((23, 17), (27, 27), (28, 27)):
            self.assertEqual(self.run_counts('--direct', k, level),
                             {(k, level): self.saved[k, level]})


if __name__ == '__main__':
    unittest.main()
