"""Uniform Monte Carlo estimates of Q_k-alpha*k with raw integer moments.

These are sampled estimates with estimated standard errors, not rigorous
confidence bounds. Defaults reproduce data/mean_residuals.csv.
"""
import argparse
import csv
from math import log, sqrt
from random import Random
import sys

from dyadic import length

DEFAULT_SAMPLES = {64: 500000, 128: 500000, 256: 500000, 512: 500000,
                   1024: 200000, 2048: 50000, 4096: 20000}


def sample(k, samples, seed):
    if k < 1 or samples < 2:
        raise ValueError('require k >= 1 and at least two samples')
    rng = Random(seed)
    n = 1 << k
    total = total_squared = 0
    for _ in range(samples):
        ell = length(k, rng.randrange(1, n+1))
        total += ell
        total_squared += ell*ell
    mean = total/samples
    standard_error = sqrt((samples*total_squared-total*total)/(samples*samples*(samples-1)))
    alpha = log(2)/(1+log(2))
    return dict(k=k, samples=samples, seed=seed, sum_length=total,
                sum_squared_length=total_squared, mean=mean,
                standard_error=standard_error, mean_minus_alpha_k=mean-alpha*k)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('k', nargs='*', type=int, default=list(DEFAULT_SAMPLES))
    parser.add_argument('--samples', type=int)
    args = parser.parse_args()
    writer = None
    for k in args.k:
        count = args.samples if args.samples is not None else DEFAULT_SAMPLES.get(k, 100000)
        row = sample(k, count, 20261101+k)
        if writer is None:
            writer = csv.DictWriter(sys.stdout, fieldnames=row, lineterminator='\n')
            writer.writeheader()
        writer.writerow(row)
        sys.stdout.flush()


if __name__ == '__main__':
    main()
