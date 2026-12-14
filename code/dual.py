"""Finite arithmetic checks for the two differences in research/drafts/sections/dual.tex."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from math import gcd, prod


def phases(q, coefficient, k):
    """Unnormalized complete Kloosterman sum as counts of q-th roots."""
    return Counter((coefficient*pow(x, -1, q)+k*x) % q
                   for x in range(1, q) if gcd(x, q) == 1)


def crt_phases(factors, coefficient, k):
    """Convolve independent local histograms, retaining exponents modulo q."""
    q = prod(factors)
    result = Counter({0: 1})
    for r in factors:
        lift = q // r
        scale = pow(lift, -1, r)
        if gcd(coefficient, r) == 1:
            # x -> scale*coefficient/x, valid even for a zero second argument.
            local = phases(r, scale**2*coefficient*k, 1)
        else:
            local = phases(r, scale*coefficient, scale*k)
        fresh = Counter()
        for (x, a), (y, b) in product(result.items(), local.items()):
            fresh[(x+lift*y) % q] += a*b
        result = fresh
    return result


def normal_shifts(p):
    """Multiplicity types of the four shifts with both increments nonzero."""
    types = Counter()
    for a, b in product(range(1, p), repeat=2):
        shifts = Counter([0, a, b, (a+b) % p])
        types[''.join(map(str, sorted(shifts.values())))] += 1
    return dict(sorted(types.items()))


def exponents(u):
    """Base-q exponents for the critical range. Use exact rational numbers."""
    b, kappa = F(3, 14), F(1, 28)
    if not b-2*kappa <= u <= b+2*kappa:
        raise ValueError('outside the critical range')
    q1, q2 = F(7, 28), F(5, 28)
    q3 = 1-q1-q2
    c = kappa-max(F(0), b-u)/2
    d = b+u
    return {
        'saving': str(c),
        'first_shift_over_D': str(q1+2*c-d),
        'second_shift_over_D': str(q2+4*c-d),
        'D_over_q3': str(d-q3),
        'phase_variation': str(u+q1+q2+6*c-2*d),
        'completed_sum_over_target': str(q3/2-d+4*c)
    }


def report():
    rows = []
    for factors in ((8, 3, 5), (9, 5, 7), (4, 7, 11), (3, 5, 13)):
        q = prod(factors)
        count = 0
        for coeff, k in product((1, 2, 3, 5, 14, 0), range(q)):
            if phases(q, coeff, k) != crt_phases(factors, coeff, k):
                raise ArithmeticError((q, coeff, k))
            count += 1
        rows.append({'factors': list(factors), 'q': q, 'comparisons': count})
    return {
        'crt': rows,
        'shift_multiplicities': {str(p): normal_shifts(p)
                                 for p in (3, 5, 7, 11, 13, 17, 19, 23, 29)},
        'scales': {str(u): exponents(u) for u in (F(1, 7), F(3, 14), F(2, 7))}
    }


if __name__ == '__main__':
    print(json.dumps(report(), indent=2))
