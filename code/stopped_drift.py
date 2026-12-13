"""Actual odd-input valuation drift stopped at an odd-part cutoff.

Raw sums are integer-exact; samples and estimated standard errors do not
prove a drift bound. Cutoff 1 includes all nonterminal steps.
"""
import argparse
import csv
import json
from random import Random
import sys

from valuation_drift import moment_row

DEFAULTS = {64: 100000, 256: 50000, 1024: 20000}


def trajectory(k, b, cutoff):
    """Return (stopped steps, valuation sum, exit odd part, tail steps, tail valuation)."""
    if k < 1 or not 1 <= b <= 1 << k or cutoff < 1:
        raise ValueError('invalid exponent, numerator, or cutoff')
    n = 1 << k
    steps = valuation = tail_steps = tail_valuation = 0
    exit_odd = None
    while True:
        odd = b//(b & -b)
        if odd == 1:
            return steps, valuation, exit_odd or 1, tail_steps, tail_valuation
        if odd < cutoff and exit_odd is None:
            exit_odd = odd
        q, b = divmod(n, b)
        v = (q & -q).bit_length()-1
        if exit_odd is None:
            steps += 1
            valuation += v
        else:
            tail_steps += 1
            tail_valuation += v


def sample_rows(k, samples, max_power=12):
    if k < 1 or samples < 2 or max_power < 0:
        raise ValueError('expected positive exponent and at least two samples')
    n = 1 << k
    seed = 20261028+k
    rng = Random(seed)
    total = [0]*(max_power+1)
    squared = [0]*(max_power+1)
    lengths = [0]*(max_power+1)
    for _ in range(samples):
        b = (rng.getrandbits(k-1) << 1) | 1
        costs = [0]*(max_power+1)
        counts = [0]*(max_power+1)
        while True:
            odd = b//(b & -b)
            if odd == 1:
                break
            q, b = divmod(n, b)
            v = (q & -q).bit_length()-1
            index = min(max_power, odd.bit_length()-1)
            costs[index] += 1-v
            counts[index] += 1
        drift = steps = 0
        for j in range(max_power, -1, -1):
            drift += costs[j]
            steps += counts[j]
            total[j] += drift
            squared[j] += drift*drift
            lengths[j] += steps
    for j in range(max_power+1):
        row = moment_row(k, samples, seed, total[j], squared[j])
        row.update(cutoff=1 << j, stopped_step_sum=lengths[j],
                   mean_stopped_steps=lengths[j]/samples,
                   second_moment_over_k=squared[j]/(samples*k))
        yield row


def shifted_tail_counterexample():
    """Odd lengths at denominator128 are not dominated by old lengths plus1."""
    old = [0]*65
    new = [0]*129
    for b in range(1, 65):
        old[b] = 1+old[64 % b]
    for b in range(1, 129):
        new[b] = 1+new[128 % b]
    return dict(old_denominator=64, new_denominator=128, old_threshold=3,
                new_threshold=4, old_exceeding=sum(v > 3 for v in old[1:]),
                new_odd_exceeding=sum(v > 4 for v in new[1::2]), population=64)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('exponents', nargs='*', type=int, default=list(DEFAULTS))
    parser.add_argument('--samples', type=int)
    parser.add_argument('--counterexample', action='store_true')
    args = parser.parse_args()
    if args.counterexample:
        print(json.dumps(shifted_tail_counterexample(), indent=2))
        return
    if args.samples is not None and args.samples < 2:
        parser.error('samples must be at least two')
    writer = None
    for k in args.exponents:
        for row in sample_rows(k, args.samples or DEFAULTS.get(k, 20000)):
            if writer is None:
                writer = csv.DictWriter(sys.stdout, fieldnames=row, lineterminator='\n')
                writer.writeheader()
            writer.writerow(row)
        sys.stdout.flush()


if __name__ == '__main__':
    main()
