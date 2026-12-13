"""Exact limiting congruence profiles and their Romanoff second moments.

The profile is a residue-average limit, not a pointwise dyadic orbit law.
The finite-q comparisons use floating-point conditional averages.
"""
import argparse
import csv
from fractions import Fraction
from math import fsum, lcm, log
import sys

from visit_mod_three import conditional_weights


def factor_odd(modulus):
    if modulus < 1 or modulus % 2 == 0:
        raise ValueError('expected a positive odd modulus')
    factors = []
    p = 3
    while p*p <= modulus:
        a = 0
        while modulus % p == 0:
            modulus //= p
            a += 1
        if a:
            factors.append((p, a))
        p += 2
    if modulus > 1:
        factors.append((modulus, 1))
    return factors


def order_two(modulus):
    """Multiplicative order, including order_two(1) = 1."""
    factor_odd(modulus)
    if modulus == 1:
        return 1
    residue, order = 2 % modulus, 1
    while residue != 1:
        residue = 2*residue % modulus
        order += 1
    return order


def stationary_profile(modulus):
    factors = factor_odd(modulus)
    result = []
    for r in range(modulus):
        value = Fraction(1)
        for p, a in factors:
            partial = sum((r-1) % p**j == 0 for j in range(1, a))
            value *= Fraction(p, p+1)*(1+Fraction(p-1, p)*partial
                                      +((r-1) % p**a == 0))
        result.append(value)
    return result


def limiting_profile(modulus):
    """Average the stationary profile over each multiplication-by-two orbit."""
    stationary = stationary_profile(modulus)
    result = [None]*modulus
    for start in range(modulus):
        if result[start] is not None:
            continue
        orbit = []
        r = start
        while not orbit or r != start:
            orbit.append(r)
            r = 2*r % modulus
        average = sum((stationary[r] for r in orbit), Fraction())/len(orbit)
        for r in orbit:
            result[r] = average
    return result


def second_moment(modulus):
    """Exact divisor formula, requiring no enumeration modulo modulus."""
    terms = [(1, Fraction(1))]  # (multiplicative order, coefficient)
    base = Fraction(1)
    for p, a in factor_odd(modulus):
        local_base = 1-Fraction(1, (p+1)**2)
        base *= local_base
        factors = [(1, Fraction(1))]
        for j in range(1, a+1):
            b = (Fraction(p-1, (p+1)*p**j) if j < a
                 else Fraction(p*p, (p+1)**2*p**j))
            factors.append((order_two(p**j), b/local_base))
        terms = [(lcm(old_order, order), coefficient*factor)
                 for old_order, coefficient in terms for order, factor in factors]
    return base*sum((coefficient/order for order, coefficient in terms), Fraction())


def profile_at_one(modulus):
    """Exact exceptional value, using the positive divisor expansion."""
    terms = [(1, Fraction(1))]
    base = Fraction(1)
    for p, a in factor_odd(modulus):
        base *= Fraction(p, p+1)
        local = [(1, Fraction(1))]
        for j in range(1, a+1):
            beta = Fraction(p-1, p) if j < a else Fraction(1)
            local.append((order_two(p**j), beta))
        terms = [(lcm(old_order, order), coefficient*factor)
                 for old_order, coefficient in terms for order, factor in local]
    return base*sum((coefficient/order for order, coefficient in terms), Fraction())


def moment_rows():
    for bound in (3, 5, 7, 9, 11, 15, 21, 25, 27, 31, 37, 43):
        modulus = 1
        for a in range(1, bound+1, 2):
            modulus = lcm(modulus, a)
        value = second_moment(modulus)
        at_one = profile_at_one(modulus)
        yield dict(odd_lcm_cutoff=bound, modulus=modulus,
                   exact_second_moment=str(value), second_moment=float(value),
                   variance=float(value-1), exact_profile_at_one=str(at_one),
                   profile_at_one=float(at_one))


def comparison_rows(max_k, moduli):
    c = 2/(1+log(2))
    for modulus in moduli:
        expected = limiting_profile(modulus)
        values = conditional_weights(1 << max_k, modulus)
        for k in range(1, max_k+1):
            q = 1 << k
            errors = [values[r][q]/q-c*float(expected[r]) for r in range(modulus)]
            yield dict(modulus=modulus, k=k, quotient=q,
                       max_absolute_error=max(map(abs, errors)),
                       mean_squared_error=fsum(x*x for x in errors)/modulus,
                       second_moment=fsum((values[r][q]/q)**2
                                         for r in range(modulus))/modulus,
                       limiting_second_moment=c*c*float(second_moment(modulus)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--moments', action='store_true')
    parser.add_argument('--max-k', type=int, default=12)
    parser.add_argument('--moduli', nargs='+', type=int, default=[3, 7, 9, 15, 21, 25, 27, 63, 105])
    args = parser.parse_args()
    if not 1 <= args.max_k <= 18:
        parser.error('implemented reproduction range is 1..18')
    rows = moment_rows() if args.moments else comparison_rows(args.max_k, args.moduli)
    writer = None
    for row in rows:
        if writer is None:
            writer = csv.DictWriter(sys.stdout, fieldnames=row, lineterminator='\n')
            writer.writeheader()
        writer.writerow(row)


if __name__ == '__main__':
    main()
