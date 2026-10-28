import json
from pathlib import Path
import unittest

from entry_quotient_obstruction import (block_states, isolated_entry, literal_group,
                                       order_two_fast, report)
from level_blocks import block_length
from residue_profile import order_two


class EntryQuotientObstruction(unittest.TestCase):
    def test_periods_against_literal_power_cycles(self):
        for modulus in range(1, 501, 2):
            self.assertEqual(order_two_fast(modulus), order_two(modulus))

    def test_modular_blocks_against_literal_divisions(self):
        for k in range(2, 11):
            for mu in range(3, 1 << k, 2):
                self.assertEqual(len(block_states(k, mu)), block_length(k, mu))

    def test_full_and_odd_input_counterexamples_agree(self):
        full = literal_group(17, 14, 200)
        odd = literal_group(17, 14, 200, odd_only=True)
        self.assertEqual(full, odd)
        self.assertEqual(full, ({1: 10, 4: 58}, {653: 58, 655: 10}))

    def test_isolation_by_exact_quotient_intervals_and_lifted_divisions(self):
        for k, mu in ((4, 3), (7, 5), (7, 23), (8, 9)):
            row = isolated_entry(k, mu)
            self.assertLess(row['original_exponent'], 10000)
            n = 1 << row['original_exponent']
            parent = row['odd_predecessor']
            quotient, remainder = divmod(n, parent)
            self.assertEqual(remainder, 2*mu)
            self.assertEqual(quotient % 4, 2)
            self.assertEqual(n//(quotient+1)+1, parent)
            self.assertEqual(n//quotient, parent)
            # Follow the actual lifted block independently of modular pow().
            state, visits = remainder, 0
            while n % state:
                digit, state = divmod(n, state)
                visits += 1
                if digit % 2 == 0:
                    break
            self.assertEqual(visits, row['conditional_block_mean'])

    def test_saved_certificates_reproduce(self):
        root = Path(__file__).resolve().parents[1]
        saved = json.loads((root/'data/entry_quotient_obstruction.json').read_text())
        self.assertEqual(json.loads(json.dumps(report())), saved)
        for row in saved['isolated_family']:
            self.assertEqual(row['original_exponent'], row['remaining_exponent']+1)
            self.assertGreaterEqual(row['conditional_block_mean'], row['requested_minimum'])
            self.assertGreaterEqual(row['original_exponent'],
                                    row['unique_predecessor_threshold'].bit_length())


if __name__ == '__main__':
    unittest.main()
