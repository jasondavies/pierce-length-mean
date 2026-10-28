"""Diagnostics for the residue second-moment divergence theorem.

These are uniform-residue calculations, not averages on dyadic trajectories.
The asymptotic lower bound is analytic; finite diagnostics do not prove it.
"""
import argparse
import csv
from fractions import Fraction
from math import fsum, log
import sys


def factorization(n):
    if n < 1:
        raise ValueError('expected a positive integer')
    factors = []
    p = 2
    while p*p <= n:
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        if exponent:
            factors.append((p, exponent))
        p = 3 if p == 2 else p+2
    if n > 1:
        factors.append((n, 1))
    return factors


def alpha(d):
    if d < 1 or d % 2 == 0:
        raise ValueError('expected a positive odd denominator')
    result = Fraction(1, d)
    for p, _ in factorization(d):
        result *= Fraction(p, p+1)
    return result


def ramanujan(d, n):
    result = 1
    for p, exponent in factorization(d):
        power = p**exponent
        if n % power == 0:
            result *= power-power//p
        elif n % (power//p) == 0:
            result *= -power//p
        else:
            return 0
    return result


def correlation(cutoff, n):
    """Exact finite Ramanujan correlation; n=0 gives diagonal energy."""
    if cutoff < 1:
        raise ValueError('expected a positive cutoff')
    return sum((alpha(d)**2*ramanujan(d, n)
                for d in range(1, cutoff+1, 2)), Fraction())


def valuation_weights(q, exact=False):
    """Return w[q,v], retaining only the mark degrees needed for Omega_q."""
    if q < 1:
        raise ValueError('expected a positive quotient')
    degree = q.bit_length()-1
    zero = Fraction() if exact else 0.0
    one = Fraction(1) if exact else 1.0
    probability = [one]+[zero]*degree
    wanted = {q >> v: v for v in range(degree+1)}
    weights = [zero]*(degree+1)
    for t in range(1, q+1):
        digit = t-1
        # Odd digits have mark zero and leave this distribution unchanged.
        if digit and digit % 2 == 0:
            mark = (digit & -digit).bit_length()-1
            for j in range(degree, -1, -1):
                probability[j] = (digit*probability[j]
                                  + (probability[j-mark] if j >= mark else zero))/t
        if t in wanted:
            v = wanted[t]
            weights[v] = sum((2**j*probability[j] for j in range(v+1)), zero)*t/q
    return weights


def marked_fourier(q, modulus):
    """Complex marked Fourier recurrence, including nonprimitive indices."""
    from cmath import exp, pi
    if q < 1 or modulus < 1 or modulus % 2 == 0:
        raise ValueError('expected positive quotient and odd modulus')
    values = [[0j]*modulus]
    values[0][0] = 1.0
    phases = [exp(-2j*pi*a/modulus) for a in range(modulus)]
    for digit in range(1, q):
        mark = (digit & -digit).bit_length()-1
        updated = [[0j]*modulus for _ in range(len(values)+mark)]
        for j, row in enumerate(values):
            for a in range(modulus):
                updated[j][a] += digit*row[a]/(digit+1)
                updated[j+mark][a] += phases[a]*row[-a*digit % modulus]/(digit+1)
        values = updated
    return values


def row(q, cutoff):
    weights = valuation_weights(q)
    diagonal = float(correlation(cutoff, 0))*fsum(w*w for w in weights)
    off_diagonal = fsum(2*float(correlation(cutoff, (1 << gap)-1))
                       *fsum(weights[v]*weights[v+gap]
                             for v in range(len(weights)-gap))
                       for gap in range(1, len(weights)))
    center = log(q)/(1+log(2))
    return dict(quotient=q, frequency_cutoff=cutoff,
                residue_mean_over_q=fsum(weights),
                valuation_center=center,
                valuation_squared_mass=fsum(w*w for w in weights),
                scaled_valuation_squared_mass=log(q)**0.5*fsum(w*w for w in weights),
                reference_diagonal_energy=diagonal,
                reference_off_diagonal_energy=off_diagonal,
                reference_total_energy=diagonal+off_diagonal)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('exponents', type=int, nargs='*', default=[4, 8, 12, 16, 20])
    parser.add_argument('--cutoff', type=int, default=63)
    args = parser.parse_args()
    if args.cutoff < 1 or any(k < 1 or k > 24 for k in args.exponents):
        parser.error('expected a positive cutoff and exponents in 1..24')
    writer = None
    for k in args.exponents:
        result = row(1 << k, args.cutoff)
        if writer is None:
            writer = csv.DictWriter(sys.stdout, fieldnames=result, lineterminator='\n')
            writer.writeheader()
        writer.writerow(result)


if __name__ == '__main__':
    main()
