"""Integer certificates for a sufficient shifted metric-cap criterion.

This certifies an analytic inequality using the short-trajectory lower bound
and clock-tail upper bound in the notebook. It does not enumerate the grid
or evaluate its actual capped mean at these enormous exponents.
"""
from fractions import Fraction
import json

from block_first_tail import factor_trial


def certificate(k, m, max_cap, max_shift):
    if m <= 1 or m % 2 == 0 or k < 3*m:
        raise ValueError('require odd m > 1 and k >= 3*m')
    if max_cap < 2 or max_shift < 0 or k-1-max_shift < 8*max_cap:
        raise ValueError('require cap >= 2 and k-1-shift >= 8*cap')
    factors = factor_trial(m)
    u = 1
    for _, exponent in factors:
        u *= exponent+1
    lhs = k**u
    rhs = 24*max_cap*(1 << max_shift)*(k+1)**(2*max_cap-1)*(3*m)**u
    ratio = Fraction(lhs, rhs)
    return dict(k=k, odd_parameter=m, factorization=factors, divisor_count=u,
                max_cap=max_cap, max_shift=max_shift,
                clock_horizon_min=k-1-max_shift,
                criterion_ratio=dict(numerator=ratio.numerator, denominator=ratio.denominator),
                criterion_holds=lhs > rhs)


def certificates():
    rows = [certificate(10**6, 945, 3, 10),
            certificate(10**12, 255255, 8, 512)]
    assert all(row['criterion_holds'] for row in rows)
    return rows


if __name__ == '__main__':
    print(json.dumps(certificates(), indent=2))
