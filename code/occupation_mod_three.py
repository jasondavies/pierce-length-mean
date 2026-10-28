"""Limiting initial-band occupation by odd parts divisible by three.

The three-state residue process retains its dependence on the selected digits
and on their valuations. It is not an independence model for actual remainders.
"""
import argparse
import csv
from fractions import Fraction
from math import log
import sys


def marked_profile(max_distance, exact=False):
    if not 1 <= max_distance <= 22:
        raise ValueError('max_distance must be between 1 and 22')
    zero = Fraction(0) if exact else 0.0
    third = Fraction(1, 3) if exact else 1/3
    probability = [[zero]*3 for _ in range(max_distance+1)]
    probability[0] = [third]*3
    result = [zero]*(max_distance+1)
    for q in range(1, 1 << max_distance):
        bits = q.bit_length()
        convolved = zero
        for j in range(max_distance-bits+1):
            convolved = (probability[j][0]+convolved)/2
            result[bits+j] += convolved/(q+1)
        v = (q & -q).bit_length()-1
        for j in range(max_distance, -1, -1):
            target = [zero]*3
            if j >= v:
                for r in range(3):
                    target[(1-q*r) % 3] += probability[j-v][r]
            probability[j] = [(q*probability[j][r]+target[r])/(q+1)
                              for r in range(3)]
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('max_distance', type=int, nargs='?', default=18)
    parser.add_argument('--exact', action='store_true')
    args = parser.parse_args()
    values = marked_profile(args.max_distance, args.exact)
    alpha = log(2)/(1+log(2))
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['distance', 'limiting_divisible_visits', 'difference_from_alpha_over_four',
                     'exact_value'])
    for d in range(1, len(values)):
        writer.writerow([d, float(values[d]), float(values[d])-alpha/4,
                         str(values[d]) if args.exact else ''])


if __name__ == '__main__':
    main()
