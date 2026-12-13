"""First three moments of the continuous valuation clock, by prefix products.

This computes the actual continuous digit law, not the i.i.d. renewal model.
The factorial-moment identity is E[(X_D)_r] = r sum_{d<=D} [z^d]
(d/du)^(r-1) H(z,u)|_{u=1}, where H counts selected digits by clock
coordinate and the number of preceding selected digits. The implementation
is independent of the count-state distribution recursion in metric_clock.py.
"""
import argparse
import csv
from fractions import Fraction
from math import log
import sys


def clock_moments(max_distance, *, exact=False):
    """Return (mean, variance, third central moment) for D=0..max_distance."""
    if not 0 <= max_distance <= 24:
        raise ValueError("max_distance must be between 0 and 24")
    number = Fraction if exact else float
    zero, one = number(0), number(1)
    # Derivatives of A_q(z,u)/q at u=1, of orders zero, one, and two.
    p = [[zero]*(max_distance+1) for _ in range(3)]
    p[0][0] = one
    profile = [[zero]*(max_distance+1) for _ in range(3)]
    for q in range(1, 1 << max_distance):
        bits = q.bit_length()
        top = max_distance-bits
        for order in range(3):
            convolved = zero
            for s in range(top+1):
                convolved = (p[order][s]+convolved)/2
                profile[order][bits+s] += convolved/(q+1)
        gain = (q & -q).bit_length()-1
        # The maximum relevant degree only decreases as q increases.
        # Descending order/degree preserves all old coefficients on the RHS.
        for order in range(2, -1, -1):
            for s in range(top, -1, -1):
                selected = p[order][s-gain] if s >= gain else zero
                derivative = (order*p[order-1][s-gain]
                              if order and s >= gain else zero)
                p[order][s] = (q*p[order][s]+selected+derivative)/(q+1)
    factorial = [zero]*3
    result = []
    for d in range(max_distance+1):
        for order in range(3):
            factorial[order] += (order+1)*profile[order][d]
        mean = factorial[0]
        second = factorial[1]+mean
        third = factorial[2]+3*factorial[1]+mean
        result.append((mean, second-mean**2, third-3*mean*second+2*mean**3))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('max_distance', type=int, nargs='?', default=20)
    args = parser.parse_args()
    if not 1 <= args.max_distance <= 24:
        parser.error('max_distance must be between 1 and 24')
    alpha = log(2)/(1+log(2))
    sigma2 = log(2)*(1+2*log(2)**2)/(1+log(2))**3
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['distance', 'mean', 'mean_minus_alpha_d', 'variance',
                     'variance_per_distance', 'clt_variance_parameter', 'skewness'])
    for d, (mean, var, third) in enumerate(clock_moments(args.max_distance)):
        if d:
            writer.writerow([d, mean, mean-alpha*d, var, var/d,
                             sigma2, third/var**1.5])


if __name__ == '__main__':
    main()
