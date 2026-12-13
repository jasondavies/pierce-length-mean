from array import array
from collections import Counter
import csv
from fractions import Fraction
import json
from pathlib import Path
import unittest

from block_tail_global import generation_histogram, global_rows, report
from block_tail_report import read_histograms

ROOT = Path(__file__).resolve().parents[1]


def generation_graph(k, step):
    """An independent dynamic-programming pushforward of source counts."""
    n = 1 << k
    remaining = bytearray(n)
    for m in range(1, n):
        q, r = divmod(n, m)
        if r:
            remaining[m] = 1+(remaining[r] if q % 2 else 0)
    mass = array('I', [1])*n
    mass[0] = 0
    for _ in range(step):
        following = array('I', [0])*n
        for m in range(1, n):
            r = n % m
            if r:
                following[r] += mass[m]
        mass = following
    result = Counter()
    for m in range(1, n):
        if remaining[m] and mass[m]:
            result[remaining[m]] += mass[m]
    return dict(result)


class GlobalBlockTails(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with (ROOT/'data/block_tail_counts.csv').open() as stream:
            cls.histograms = read_histograms(stream)

    def test_saved_aggregate_counts_and_bound(self):
        generated = list(global_rows(self.histograms))
        with (ROOT/'data/block_tail_global.csv').open() as stream:
            saved = [{key: int(value) for key, value in row.items()} for row in csv.DictReader(stream)]
        self.assertEqual(generated, saved)
        self.assertEqual(max(row['original_exponent'] for row in saved), 31)
        self.assertTrue(all(row['half_tail_margin'] >= 0 for row in saved if row['at_least'] >= 2))
        self.assertEqual(max(Fraction(row['entries_at_least_next'], row['entries_at_least'])
                             for row in saved if row['at_least'] >= 2), Fraction(51, 104))
        for k in range(2, 32):
            rows = [r for r in saved if r['original_exponent'] == k]
            total = sum(r['entries_at_least'] for r in rows)
            self.assertLessEqual(total, rows[0]['entries_at_least']+2*rows[1]['entries_at_least']
                                 if len(rows) > 1 else rows[0]['entries_at_least'])

    def test_generation_counterexamples(self):
        generated = report(self.histograms)
        saved = json.loads((ROOT/'data/block_tail_global.json').read_text())
        self.assertEqual(json.loads(json.dumps(generated)), saved)
        for row in generated['fixed_generation_counterexamples']:
            self.assertEqual(row['histogram'], generation_graph(row['original_exponent'], row['step']))
        self.assertEqual(generated['fixed_generation_counterexamples'][0]['histogram'][13], 20)
        self.assertEqual(generated['fixed_generation_counterexamples'][0]['histogram'][14], 12)
        self.assertEqual(generated['fixed_generation_counterexamples'][1]['histogram'][12], 21)
        self.assertEqual(generated['fixed_generation_counterexamples'][1]['histogram'][13], 12)

    def test_occupation_identity_after_summing_generations(self):
        rows = list(global_rows(self.histograms))
        for k in range(2, 10):
            combined = Counter()
            for step in range(20):
                hist = generation_histogram(k, step)
                self.assertEqual(hist, generation_graph(k, step))
                combined.update(hist)
            expected = {r['at_least']: r['entries_at_least'] for r in rows
                        if r['original_exponent'] == k}
            self.assertEqual(dict(combined), expected)


if __name__ == '__main__':
    unittest.main()
