"""Regression checks: python3 -m unittest discover -s code -p 'test_*.py'."""
import copy
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
import pierce_length_mean

ROOT = Path(__file__).resolve().parent.parent


class PythonToolsTests(unittest.TestCase):
    def test_explicit_sample_counts(self):
        rows = {'lcm': 9, 'hcn': 7, 'tuned': 5, 'primes': 4, 'pow2': 3, 'shcn_model': 5}
        for family, count in rows.items():
            for samples in (1, 3000, 10000):
                with self.subTest(family=family, samples=samples):
                    with patch.object(pierce_length_mean, 'truth', return_value=1) as truth, \
                         patch.object(pierce_length_mean, 'model', return_value=1) as model, \
                         redirect_stdout(io.StringIO()):
                        pierce_length_mean.main([family, str(samples)])
                    expected_truth = [] if family == 'shcn_model' else [samples] * count
                    expected_model = samples if family == 'shcn_model' else max(samples, 2000)
                    self.assertEqual([call.args[1] for call in truth.call_args_list], expected_truth)
                    self.assertEqual([call.args[1] for call in model.call_args_list],
                                     [expected_model] * count)

    def test_default_sample_counts(self):
        defaults = {
            'lcm': ([3000] * 9, [3000] * 9),
            'hcn': ([3000] * 7, [3000] * 7),
            'tuned': ([3000, 3000, 3000, 800, 200], [3000, 3000, 3000, 2000, 2000]),
            'primes': ([3000] * 4, [3000] * 4),
            'pow2': ([3000] * 3, [3000] * 3),
            'shcn_model': ([], [3000, 3000, 3000, 3000, 400]),
        }
        for family, (truth_counts, model_counts) in defaults.items():
            with self.subTest(family=family):
                with patch.object(pierce_length_mean, 'truth', return_value=1) as truth, \
                     patch.object(pierce_length_mean, 'model', return_value=1) as model, \
                     redirect_stdout(io.StringIO()):
                    pierce_length_mean.main([family])
                self.assertEqual([call.args[1] for call in truth.call_args_list], truth_counts)
                self.assertEqual([call.args[1] for call in model.call_args_list], model_counts)

    def test_invalid_sampler_arguments(self):
        for args in ([], ['typo'], ['pow2', '-1'], ['pow2', '0'],
                     ['pow2', 'abc'], ['pow2', '1.5'], ['pow2', '2', 'extra']):
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(ROOT / 'code/pierce_length_mean.py'), *args],
                    capture_output=True, text=True)
                self.assertGreater(result.returncode, 0)
                self.assertEqual(result.stdout, '')
                self.assertIn('usage:', result.stderr)
                self.assertNotIn('Traceback', result.stderr)

    def test_prime_certificates(self):
        family = pierce_length_mean.prime_family()
        self.assertEqual([e for e, _ in family], [20, 50, 100, 200])
        certs = json.loads((ROOT / 'data/prime_certificates.json').read_text())
        for entry in certs:
            cert = entry['certificate']
            self.assertTrue(pierce_length_mean.verify_prime_certificate(cert))
            bad = copy.deepcopy(cert)
            bad['witness'] = 1
            self.assertFalse(pierce_length_mean.verify_prime_certificate(bad))
            bad = copy.deepcopy(cert)
            bad['n'] *= 3
            self.assertFalse(pierce_length_mean.verify_prime_certificate(bad))
        self.assertTrue(pierce_length_mean.verify_prime_certificate(
            {'n': 23, 'witness': 2, 'factor': {'n': 11}}))
        for n in (0, 1, 4, 341, 561, 318665857834031151167461):
            self.assertFalse(pierce_length_mean.verify_prime_certificate({'n': n}))
        # A prime factor must be large enough: the Fermat condition alone is insufficient.
        self.assertFalse(pierce_length_mean.verify_prime_certificate(
            {'n': 341, 'witness': 2, 'factor': {'n': 5}}))

    def test_prime_experiment_reproduces_data(self):
        output = subprocess.check_output(
            [sys.executable, str(ROOT / 'code/pierce_length_mean.py'), 'primes'], text=True)
        self.assertEqual(output, (ROOT / 'data/primes.txt').read_text())

    def test_inequality_success(self):
        result = subprocess.run(
            [sys.executable, str(ROOT / 'code/fixed_a_inequality_check.py')],
            capture_output=True, text=True)
        self.assertEqual(result.returncode, 0)
        self.assertEqual(result.stdout, (ROOT / 'data/fixed_a_inequality_check.txt').read_text())

    def test_inequality_failure_exit(self):
        # Inject an invalid zero bound without changing the checked numerators.
        script = ('import fixed_a_inequality_check as c; '
                  'c.mu_cross = lambda X, d: 0; c.S = lambda X: 0; '
                  'raise SystemExit(c.main())')
        result = subprocess.run([sys.executable, '-c', script], cwd=ROOT / 'code',
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 1)
        self.assertIn('violations: 72 of 72', result.stdout)


class ExhaustiveToolTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory(prefix='pierce-tests-')
        cls.addClassCleanup(cls.temp.cleanup)
        cls.binary = Path(cls.temp.name) / 'fixed_denominator'
        cls.source = ROOT / 'code/fixed_denominator.c'
        subprocess.run(['gcc', '-std=c11', '-Wall', '-Wextra', '-Werror', '-O2',
                        '-o', str(cls.binary), str(cls.source), '-lm'], check=True)

    def test_invalid_arguments(self):
        for args in ([], ['abc'], ['0'], ['1'], ['-1'], ['2x'], ['2', '3'], ['9' * 100]):
            with self.subTest(args=args):
                result = subprocess.run([str(self.binary), *args], capture_output=True, text=True)
                self.assertGreater(result.returncode, 0)
                self.assertEqual(result.stdout, '')
                self.assertTrue(result.stderr)

    def test_stored_exhaustive_results(self):
        output = ''.join(subprocess.check_output([str(self.binary), str(a)], text=True)
                         for a in (1000003, 1048576, 720720, 997920, 1081080, 999983))
        self.assertEqual(output, (ROOT / 'data/fixed_a_1e6.txt').read_text())

    def test_long_histograms_and_overflow(self):
        # Exercise the production histogram functions with an actual length-44 chain,
        # without allocating the 8 GB occupancy table for its denominator.
        harness = Path(self.temp.name) / 'histograms.c'
        harness.write_text('#define main checker_main\n#include ' + json.dumps(str(self.source)) +
                           '\n#undef main\n' + r'''
int main(void) {
    long histL[HIST_BINS + 1] = {0}, histH[HIST_BINS + 1] = {0};
    long a = 1000000007, m = 606785994, length = 0, hit = -1;
    while (m > 0) {
        if (m == 1) hit = length;
        length++;
        m = a % m;
    }
    histogram_add(histL, length);
    histogram_add(histH, hit);
    histogram_add(histL, 199);
    histogram_add(histL, 200);
    histogram_add(histL, 5000);
    histogram_print("L", histL); printf("\n");
    histogram_print("h", histH); printf("\n");
    return 0;
}
''')
        binary = Path(self.temp.name) / 'histograms'
        subprocess.run(['gcc', '-std=c11', '-Wall', '-Wextra', '-Werror', '-O2',
                        '-o', str(binary), str(harness), '-lm'], check=True)
        output = subprocess.check_output([str(binary)], text=True)
        self.assertEqual(output, '  hist L: 44:1 199:1 >=200:2\n  hist h: 43:1\n')


if __name__ == '__main__':
    unittest.main()
