"""Actual dyadic signed and absolute discrepancies from the residue baseline.

Visit counts are exact integers. Residue averages and discrepancies use floats.
"""
from array import array
import argparse
import csv
from math import fsum, log
import sys

from visit_average import average_weights


def odd_visit_counts(k):
    """Entry j counts inputs visiting odd part 2*j+1, by inverse-tree flow."""
    if k < 1:
        raise ValueError('k must be positive')
    n = 1 << k
    physical = array('Q', [1])*(n+1)
    for m in range(n, 0, -1):
        r = n % m
        if r:
            physical[r] += physical[m]
    visits = array('Q', [0])*(n//2)
    for mu in range(1, n, 2):
        m = mu
        while m <= n:
            visits[mu//2] += physical[m]
            m *= 2
    return visits


def rows(max_k):
    weights = average_weights(max(1, (1 << max_k)//3))
    for k in range(1, max_k+1):
        n = 1 << k
        visits = odd_visit_counts(k)
        assert visits[0] == n
        signed = fsum(visits[mu//2]-weights[n//mu] for mu in range(3, n, 2))/n
        absolute = fsum(abs(visits[mu//2]-weights[n//mu])
                        for mu in range(3, n, 2))/n
        total = sum(visits)
        yield dict(k=k, n=n, total_length=total, actual_mean=total/n,
                   signed_discrepancy=signed, absolute_discrepancy=absolute,
                   absolute_over_k=absolute/k,
                   absolute_over_log_k=absolute/log(k) if k > 1 else '')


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
