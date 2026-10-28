"""Uniform residue visit averages; these are not actual dyadic visit weights.

Compute W[q] = average_r Omega_q(r) with truncated Bernoulli products.
The output uses floating point; the analytic asymptotic is proved separately.
"""
from array import array
import argparse
import csv
from math import fsum, log
from pathlib import Path
import sys


def average_weights(limit):
    """Return W[0..limit] in O(limit log limit) time and O(limit) storage."""
    if limit < 1:
        raise ValueError('limit must be positive')
    degree = limit.bit_length()-1
    probability = [1.0]+[0.0]*degree
    offsets = array('Q', [0])*(limit+1)
    cumulative = array('d')
    for q in range(1, limit+1):
        a = q-1
        if a > 0 and a % 2 == 0:
            v = (a & -a).bit_length()-1
            for j in range(degree, -1, -1):
                probability[j] = (a*probability[j]
                                  + (probability[j-v] if j >= v else 0.0))/q
        offsets[q] = len(cumulative)
        value = 0.0
        for v in range((limit//q).bit_length()):
            value += q*(1 << v)*probability[v]
            cumulative.append(value)
    result = array('d', [0.0])*(limit+1)
    for q in range(1, limit+1):
        result[q] = fsum(cumulative[offsets[q >> v]+v]
                         for v in range(q.bit_length()))
    return result


def baseline(k, weights):
    """1 + 2^-k sum over odd 3 <= mu < 2^k of W[floor(2^k/mu)]."""
    n = 1 << k
    return 1 + fsum(weights[n//mu] for mu in range(3, n, 2))/n


def rows(max_k):
    weights = average_weights(1 << max_k)
    root = Path(__file__).resolve().parents[1]
    with (root/'data/exact.csv').open() as stream:
        actual = {int(row['k']): int(row['total'])/int(row['n'])
                  for row in csv.DictReader(stream)}
    alpha = log(2)/(1+log(2))
    euler_gamma = 0.5772156649015328606
    predicted_offset = (euler_gamma+log(2)-2)/(1+log(2))
    for k in range(1, max_k+1):
        n = 1 << k
        base = baseline(k, weights)
        continuum = fsum(weights[q]/(2*q*(q+1)) for q in range(1, n))
        yield dict(k=k, quotient=n, residue_average=weights[n],
                   average_over_q=weights[n]/n,
                   predicted_ratio=2/(1+log(2)),
                   grid_baseline=base, baseline_minus_alpha_k=base-alpha*k,
                   continuum_mean=continuum,
                   baseline_minus_one_minus_continuum=base-1-continuum,
                   predicted_offset=predicted_offset,
                   actual_mean=actual.get(k, ''),
                   signed_discrepancy=actual[k]-base if k in actual else '')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('max_k', type=int, nargs='?', default=20)
    args = parser.parse_args()
    if not 1 <= args.max_k <= 24:
        parser.error('implemented reproduction range is 1..24')
    writer = None
    for row in rows(args.max_k):
        if writer is None:
            writer = csv.DictWriter(sys.stdout, fieldnames=row, lineterminator='\n')
            writer.writeheader()
        writer.writerow(row)


if __name__ == '__main__':
    main()
