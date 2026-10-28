"""Exact total terminal-cutoff mass across all odd dyadic grids.

G_h = 2 + sum_H P(last quotient <= 2^h | odd input at exponent H).
The inverse recursion makes this finite sum computable without enumerating
the exponentially large grids at its largest possible exponent.
"""
import argparse
import csv
from fractions import Fraction
from functools import lru_cache
from math import log
import sys

from level_blocks import AncestorPolynomials


def terminal_masses(max_h):
    if not 1 <= max_h <= 9:
        raise ValueError('implemented reproduction range is 1..9')
    engine = AncestorPolynomials((1 << max_h)+1)

    @lru_cache(None)
    def discounted(q, r):
        result = Fraction(1)
        for a in range(1, q):
            v, u, inverse = engine.digits[a]
            if (1-r) % u:
                continue
            child = ((1-r)//u*inverse) % engine.moduli[a]
            result += discounted(a, child)/(1 << v)
        return result

    result = [discounted((1 << h)+1, 0) for h in range(1, max_h+1)]
    discounted.cache_clear()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('max_h', type=int, nargs='?', default=9)
    args = parser.parse_args()
    values = terminal_masses(args.max_h)
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['cutoff_exponent', 'terminal_cutoff', 'G_exact', 'G', 'G_over_h',
                     'G_over_h_squared', 'proved_limsup_upper_bound'])
    for h, value in enumerate(values, 1):
        writer.writerow([h, 1 << h, str(value), float(value), float(value)/h,
                         float(value)/(h*h), log(2)/2])


if __name__ == '__main__':
    main()
