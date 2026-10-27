"""Compute the proved fixed-distance limiting occupation profile.

This profile is an iterated limit of actual dyadic trajectories. It is not an
estimate of the finite-denominator mean, and exchanging the limits is unproved.
All arithmetic is standard-library Python; --exact uses rational arithmetic.
"""
import argparse
import csv
from fractions import Fraction
from math import log
import sys


def limiting_profile(max_distance, exact=False):
    if not 1 <= max_distance <= 24:
        raise ValueError("max_distance must be between 1 and 24")
    zero = Fraction(0) if exact else 0.0
    one = Fraction(1) if exact else 1.0
    # p[s] is the coefficient of z^s in A_q(z)/q, where
    # A_q(z) = product_{1<=a<q}(1 + z^{v2(a)}/a).
    p = [zero]*(max_distance+1)
    p[0] = one
    result = [zero]*(max_distance+1)
    for q in range(1, 1 << max_distance):
        digit_bits = q.bit_length()
        convolved = zero
        for s in range(max_distance-digit_bits+1):
            # Convolution with the initial valuation law 2^(-v-1).
            convolved = (p[s]+convolved)/2
            result[digit_bits+s] += convolved/(q+1)
        v = (q & -q).bit_length()-1
        if v:
            for s in range(max_distance, -1, -1):
                p[s] = (q*p[s]+(p[s-v] if s >= v else zero))/(q+1)
        # For odd q, selection changes no valuation, so p is unchanged.
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("max_distance", type=int, nargs="?", default=20)
    parser.add_argument("--exact", action="store_true")
    args = parser.parse_args()
    if not 1 <= args.max_distance <= 24:
        parser.error("max_distance must be between 1 and 24")
    values = limiting_profile(args.max_distance, exact=args.exact)
    alpha = log(2)/(1+log(2))
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["distance", "limiting_visits", "difference_from_alpha", "exact_value"])
    for d, value in enumerate(values[1:], 1):
        writer.writerow([d, float(value), float(value)-alpha, str(value) if args.exact else ""])


if __name__ == "__main__":
    main()
