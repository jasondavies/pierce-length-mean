"""Sample full visit-weight moments under uniform residues.

This is not a sample of dyadic trajectories. Standard errors are sampling
estimates, not rigorous bounds or a proof of bounded second moments.
"""
import argparse
import csv
from math import sqrt
from random import Random
import sys

from odd_visit_weights import OddVisitWeights

DEFAULTS = {32: 2000, 64: 2000, 128: 2000, 256: 2000,
            512: 2000, 1024: 2000, 2048: 5000, 4096: 5000, 8192: 1000}


def moment_row(q, samples, seed, total, squared, fourth, largest):
    if q < 1 or samples < 2:
        raise ValueError('expected q >= 1 and at least two samples')
    return dict(quotient=q, samples=samples, seed=seed,
                sum_weight=total, sum_squared_weight=squared,
                sum_fourth_power=fourth, largest_weight=largest,
                mean_over_q=total/(samples*q),
                second_moment_over_q_squared=squared/(samples*q*q),
                estimated_second_moment_standard_error=
                sqrt((samples*fourth-squared*squared)/(samples*samples*(samples-1)))/(q*q))


def sample(q, samples, seed):
    engine = OddVisitWeights(q)
    rng = Random(seed)
    total = squared = fourth = largest = 0
    for _ in range(samples):
        weight = engine.weight(q, rng.randrange(engine.periods[q]))
        total += weight
        squared += weight*weight
        fourth += weight**4
        largest = max(largest, weight)
    engine.count.cache_clear()
    return moment_row(q, samples, seed, total, squared, fourth, largest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('quotients', nargs='*', type=int, default=list(DEFAULTS))
    parser.add_argument('--samples', type=int)
    args = parser.parse_args()
    if args.samples is not None and args.samples < 2:
        parser.error('samples must be at least two')
    writer = None
    for q in args.quotients:
        row = sample(q, args.samples or DEFAULTS.get(q, 2000), 20261028+q)
        if writer is None:
            writer = csv.DictWriter(sys.stdout, fieldnames=row, lineterminator='\n')
            writer.writeheader()
        writer.writerow(row)
        sys.stdout.flush()


if __name__ == '__main__':
    main()
