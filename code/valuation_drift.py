"""Paired nonterminal step-minus-valuation drift on odd dyadic grids.

Sampled errors are estimated standard errors, not rigorous confidence bounds.
The initial-band drift constant has a separate exact rational enclosure.
"""
import argparse
import csv
from fractions import Fraction
import json
from math import sqrt
from pathlib import Path
from random import Random
import sys

DEFAULT_SAMPLES = {32: 100000, 64: 100000, 128: 100000, 256: 100000,
                   512: 100000, 1024: 100000, 2048: 30000, 4096: 20000}


def trajectory_drift(k, b):
    n = 1 << k
    if not 1 <= b <= n:
        raise ValueError('numerator out of range')
    initial_exponent = k-((b & -b).bit_length()-1)
    length = 0
    while b:
        q, b = divmod(n, b)
        length += 1
    terminal_exponent = q.bit_length()-1
    return length-1-initial_exponent+terminal_exponent


def moment_row(k, samples, seed, total, squared):
    return dict(k=k, samples=samples, seed=seed, sum_drift=total,
                sum_squared_drift=squared, mean_drift=total/samples,
                estimated_standard_error=sqrt((samples*squared-total*total)
                                             /(samples*samples*(samples-1))))


def sample(k, samples, seed):
    if k < 1 or samples < 2:
        raise ValueError('expected k >= 1 and samples >= 2')
    rng = Random(seed)
    total = squared = 0
    for _ in range(samples):
        d = trajectory_drift(k, (rng.getrandbits(k-1) << 1) | 1)
        total += d
        squared += d*d
    return moment_row(k, samples, seed, total, squared)


def exact_rows():
    root = Path(__file__).resolve().parents[1]/'data'
    with (root/'exact.csv').open() as stream:
        lengths = {int(r['k']): int(r['odd_total']) for r in csv.DictReader(stream)}
    terminal = {}
    with (root/'terminal_distribution.csv').open() as stream:
        for row in csv.DictReader(stream):
            k = int(row['k'])
            terminal[k] = terminal.get(k, 0)+int(row['terminal_exponent'])*int(row['odd_inputs'])
    for k, total_j in sorted(terminal.items()):
        count = 1 << (k-1)
        total = lengths[k]-(k+1)*count+total_j
        yield dict(k=k, odd_inputs=count, sum_drift=total, exact_mean=str(Fraction(total, count)),
                   mean_drift=total/count)


def euler_integral(n, terms):
    """Lower bound for integral_0^1 x^n/(1+x^n) dx, using positive terms."""
    value = Fraction()
    term = Fraction(1, 2*(n+1))
    for l in range(terms):
        value += term
        term *= Fraction((l+1)*n, 2*((l+2)*n+1))
    return value


def constant_certificate():
    max_j = terms = 48
    lower = sum((euler_integral(1 << j, terms) for j in range(max_j+1)), Fraction())
    error = Fraction(1, 1 << max_j)+Fraction(1, 1 << (terms-1))
    upper = lower+error
    scale = 10**12
    lo = lower.numerator*scale//lower.denominator
    hi = (upper.numerator*scale+upper.denominator-1)//upper.denominator
    return dict(max_j=max_j, euler_terms=terms, denominator=scale,
                lower_numerator=lo, upper_numerator=hi,
                exact_remainder_bound=str(error))


def drift_profile(max_distance, *, odd_only=False, exact=False):
    zero = Fraction() if exact else 0.0
    one = Fraction(1) if exact else 1.0
    p = [one]+[zero]*max_distance
    result = [zero]*(max_distance+1)
    for q in range(1, 1 << max_distance):
        bits = q.bit_length()
        v = (q & -q).bit_length()-1
        convolved = zero
        for j in range(max_distance-bits+1):
            convolved = p[j] if odd_only else (p[j]+convolved)/2
            result[bits+j] += (1-v)*convolved/(q+1)
        if v:
            for j in range(max_distance, -1, -1):
                p[j] = (q*p[j]+(p[j-v] if j >= v else zero))/(q+1)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('k', nargs='*', type=int, default=list(DEFAULT_SAMPLES))
    parser.add_argument('--samples', type=int)
    parser.add_argument('--exact', action='store_true')
    parser.add_argument('--constant', action='store_true')
    args = parser.parse_args()
    if args.constant:
        print(json.dumps(constant_certificate(), indent=2))
        return
    rows = exact_rows() if args.exact else (
        sample(k, args.samples if args.samples is not None else DEFAULT_SAMPLES.get(k, 100000),
               20261028+k) for k in args.k)
    writer = None
    for row in rows:
        if writer is None:
            writer = csv.DictWriter(sys.stdout, fieldnames=row, lineterminator='\n')
            writer.writeheader()
        writer.writerow(row)
        sys.stdout.flush()


if __name__ == '__main__':
    main()
