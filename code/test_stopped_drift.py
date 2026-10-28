from random import Random
import unittest

from stopped_drift import sample_rows, shifted_tail_counterexample, trajectory
from valuation_drift import trajectory_drift


class StoppedDrift(unittest.TestCase):
    def test_tail_bounds_and_full_drift_on_every_small_input(self):
        for k in range(1, 9):
            n = 1 << k
            for b in range(1, n+1):
                for cutoff in (2, 3, 4, 7, 8, 16, 33):
                    steps, value, exit_odd, tail_steps, tail_value = trajectory(k, b, cutoff)
                    self.assertEqual(steps-value+tail_steps-tail_value,
                                     trajectory_drift(k, b))
                    self.assertLess(exit_odd, cutoff)
                    self.assertLessEqual(tail_steps, cutoff//2-1)
                    self.assertLessEqual(1 << tail_value, exit_odd)

    def test_shared_sample_histograms_against_individual_stopping(self):
        for k in (7, 12):
            samples = 100
            rows = list(sample_rows(k, samples, 6))
            rng = Random(20261028+k)
            inputs = [(rng.getrandbits(k-1) << 1) | 1 for _ in range(samples)]
            for row in rows:
                paths = [trajectory(k, b, row['cutoff']) for b in inputs]
                drifts = [s-v for s,v,_,_,_ in paths]
                self.assertEqual(row['sum_drift'], sum(drifts))
                self.assertEqual(row['sum_squared_drift'], sum(d*d for d in drifts))
                self.assertEqual(row['stopped_step_sum'], sum(p[0] for p in paths))

    def test_shifted_domination_failure_by_direct_trajectories(self):
        def length(n,b):
            result = 0
            while b:
                b = n % b
                result += 1
            return result
        witness = shifted_tail_counterexample()
        self.assertEqual(sum(length(64,b)>3 for b in range(1,65)), 13)
        self.assertEqual(sum(length(128,b)>4 for b in range(1,128,2)), 14)
        self.assertEqual(witness['old_exceeding'], 13)
        self.assertEqual(witness['new_odd_exceeding'], 14)


if __name__ == '__main__':
    unittest.main()
