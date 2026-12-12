"""Deterministic samples on the tuned denominators, counting the last division.

The fast path uses python-flint. Standard Python integers give the same results.
A cutoff is specified by its number of bits, independently of floating point.
"""

import argparse
from fractions import Fraction
import json
from math import log, prod
from random import Random

from reverse_coding import primes_below


def tuned(y):
    return prod(p ** max(1, round(Fraction(y, p - 1))) for p in primes_below(y + 1))


def path(n, m, bits, fast=False):
    if fast:
        from flint import fmpz
        n, m = fmpz(n), fmpz(m)
    scale = 1 << bits
    steps = 0
    # The test n < 2**bits * m is exactly floor(n/m) < 2**bits.
    while n < m * scale:
        m = n % m
        steps += 1
    before = steps
    while m:
        m = n % m
        steps += 1
    return before, steps


def sample(y, size, seed, fast=False):
    # floor(y * 3/4 / log(2)), using a fixed rational approximation.
    bits = 3 * y * 1442695040888963 // (4 * 10**15)
    n = tuned(y)
    rng = Random(seed)
    pairs = [path(n, rng.randrange(1, n+1), bits, fast) for _ in range(size)]
    lengths = [j for _, j in pairs]
    mean = sum(lengths) / size
    average_log = log(n)
    return dict(y=y, samples=size, seed=seed, log_n=round(average_log, 8),
                cutoff_bits=bits, before=sum(i for i, j in pairs),
                sum_length=sum(lengths), sum_squares=sum(j*j for j in lengths),
                mean=round(mean, 7), mean_over_y=round(mean / y, 7),
                mean_normalized=round(mean * log(average_log) / average_log, 7),
                scaled_deficit=round((1 - mean / y)*log(y), 7))


def report(fast=False):
    return [sample(y, size, 20261212 + y, fast) for y, size in
            ((100, 5000), (300, 3000), (1000, 1000), (2000, 400), (4000, 120))]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fast", action="store_true", help="use python-flint integers")
    args = parser.parse_args()
    print(json.dumps(report(args.fast), sort_keys=True, indent=2))
