#!/usr/bin/env python3
"""Exact finite checks and exhaustive data for the truncated Pierce digit law.

No sampling: each numerator 1 <= b <= a is used. Total variation is computed
from the observed support, including the unobserved mass of the Bernoulli law.
The Gaussian comparison is an asymptotic prediction, not a certified bound.
"""
import argparse
from collections import Counter
from fractions import Fraction
from math import erf, exp, log, pi, prod, sqrt


def digit_set(a, b, cutoff):
    result = []
    while b:
        digit, b = divmod(a, b)
        if digit > cutoff:
            break
        result.append(digit)
    return tuple(result)


def histogram(a, cutoff):
    if a < 1 or cutoff < 1:
        raise ValueError("denominator and cutoff must be positive")
    return Counter(digit_set(a, b, cutoff) for b in range(1, a + 1))


def model_mass(digits, cutoff):
    return Fraction(1, (cutoff + 1) * prod(digits))


def total_variation(counts, a, cutoff):
    # sum min(p,q) only requires the support of p, even when q has 2^R atoms.
    return 1 - sum((min(Fraction(n, a), model_mass(s, cutoff))
                    for s, n in counts.items()), Fraction(0))


def gaussian_comparison(a, cutoff):
    mean = log(cutoff + 1) + sum(log(k) / (k + 1) for k in range(1, cutoff + 1))
    variance = sum(k * log(k)**2 / (k + 1)**2 for k in range(1, cutoff + 1))
    if variance == 0:
        raise ValueError("Gaussian comparison requires cutoff >= 2")
    sigma = sqrt(variance)
    third_moment_sum = 0.0
    for k in range(1, cutoff + 1):
        p = 1 / (k + 1)
        third_moment_sum += log(k)**3 * p * (1 - p) * (p**2 + (1 - p)**2)
    h = max(0, log(sigma * sqrt(2 * pi)))
    error = third_moment_sum / sigma**3 + h / (sigma * sqrt(2 * pi)) + exp(-h)
    z = (mean - log(a)) / sigma
    return (1 + erf(z / sqrt(2))) / 2, error


def finite_checks():
    """Check every atom and both information bounds using exact fractions."""
    atom_checks = bound_checks = 0
    for cutoff in range(1, 11):
        states = [tuple(k + 1 for k in range(cutoff) if mask >> k & 1)
                  for mask in range(1 << cutoff)]
        masses = {s: model_mass(s, cutoff) for s in states}
        if sum(masses.values()) != 1:
            raise AssertionError("model does not sum to one")
        for a in range(1, 101):
            counts = histogram(a, cutoff)
            for s in states:
                if abs(counts[s] - a * masses[s]) > 1:
                    raise AssertionError(("atom discrepancy", a, cutoff, s))
                atom_checks += 1
            tv = total_variation(counts, a, cutoff)
            direct_tv = sum(abs(Fraction(counts[s], a) - masses[s]) for s in states) / 2
            if tv != direct_tv:
                raise AssertionError("support formula for TV failed")
            # h=log(k); strict information inequalities correspond to strict
            # mass thresholds. Equalities at endpoints are checked too.
            for k in (1, 2, 3, 5, 10):
                upper_tail = sum(q for q in masses.values() if q < Fraction(k, a))
                lower_tail = sum(q for q in masses.values() if q < Fraction(1, a * k))
                if not lower_tail - Fraction(1, k) <= tv <= upper_tail + Fraction(1, k):
                    raise AssertionError(("information sandwich", a, cutoff, k))
                bound_checks += 1
    print(f"Passed {atom_checks} exact atom discrepancies and {bound_checks} information bounds.")


def table(denominators):
    print("a,c,R,total_variation,gaussian_prediction,finite_error_bound")
    for a in denominators:
        for c in (0.75, 1.0, 1.25, sqrt(2), 1.75, 2.0):
            cutoff = max(2, int(exp(c * sqrt(log(a)))))
            counts = histogram(a, cutoff)
            tv = total_variation(counts, a, cutoff)
            prediction, error = gaussian_comparison(a, cutoff)
            if abs(float(tv) - prediction) > error + 1e-12:
                raise AssertionError(("Gaussian finite bound", a, cutoff))
            print(f"{a},{c:.8f},{cutoff},{float(tv):.10f},"
                  f"{prediction:.10f},{error:.10f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", nargs="+", type=int, metavar="DENOMINATOR")
    args = parser.parse_args()
    if args.table:
        if any(a < 2 for a in args.table):
            parser.error("table denominators must be at least 2")
        table(args.table)
    else:
        finite_checks()
