"""Exact checks of residue averages and nonuniform discounted ancestor weights.

The average identities concern uniform residues modulo the odd factorial.
They do not assert that the residues of actual dyadic states are uniform.
"""
import argparse
import csv
from fractions import Fraction
import json
import sys

from level_blocks import AncestorPolynomials


def evaluate_half(polynomial):
    return sum((Fraction(c, 1 << j) for j, c in enumerate(polynomial)), Fraction())


def entry_polynomial(engine, q, residue):
    result = [1]
    for a in range(2, q, 2):
        v, u, inverse_two = engine.digits[a]
        if (1-residue) % u:
            continue
        child = ((1-residue)//u*inverse_two) % engine.moduli[a]
        polynomial = engine.count(a, child)
        if len(result) < len(polynomial)+v:
            result.extend([0]*(len(polynomial)+v-len(result)))
        for j, count in enumerate(polynomial):
            result[j+v] += count
    return tuple(result)


def average_product(q):
    """Product over a<q of (1 + z^v2(a)/oddpart(a)), in exact fractions."""
    result = [Fraction(1)]
    for a in range(1, q):
        v = (a & -a).bit_length()-1
        u = a >> v
        previous = result
        result = previous+[Fraction(0)]*v
        for j, value in enumerate(previous):
            result[j+v] += value/u
    return tuple(result)


def local_counterexample():
    level, mu, q = 9, 77, 6
    engine = AncestorPolynomials(q)
    residue = mu*pow(1 << level, -1, engine.moduli[q]) % engine.moduli[q]
    full = engine.count(q, residue)
    entry = entry_polynomial(engine, q, residue)
    f, a = evaluate_half(full), evaluate_half(entry)
    assert f == Fraction(45, 4) and a == Fraction(11, 4)
    def pair(x):
        return dict(numerator=x.numerator, denominator=x.denominator)
    return dict(level=level, odd_numerator=mu, current_quotient=q,
                modulus=engine.moduli[q], residue=residue,
                ancestor_polynomial=full, entry_polynomial=entry,
                discounted_ancestors=pair(f), discounted_entries=pair(a),
                ratio=pair(f/a), ancestors_minus_three_entries=pair(f-3*a))


def rows(max_h):
    if not 1 <= max_h <= 7:
        raise ValueError('implemented reproduction range is h=1..7')
    for h in range(1, max_h+1):
        q = (1 << h)+1
        engine = AncestorPolynomials(q)
        g = evaluate_half(engine.count(q, 0))
        f = evaluate_half(engine.count(q, 1))
        a = evaluate_half(entry_polynomial(engine, q, 1))
        correction = sum((evaluate_half(engine.count((1 << (j-1))+1, 0))/(1 << j)
                          for j in range(2, h+1)), Fraction())
        assert f-4*a == correction-5
        yield dict(h=h, quotient=q, at_zero=str(g), at_one=str(f),
                   entry_at_one=str(a), residue_average=q,
                   at_one_over_average=float(f/q),
                   ancestor_over_entry=float(f/a), four_comparison_error=str(f-4*a))
        engine.count.cache_clear()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('max_h', type=int, nargs='?', default=6)
    parser.add_argument('--counterexample', action='store_true')
    args = parser.parse_args()
    if args.counterexample:
        print(json.dumps(local_counterexample(), indent=2))
        return
    writer = None
    for row in rows(args.max_h):
        if writer is None:
            writer = csv.DictWriter(sys.stdout, fieldnames=row, lineterminator='\n')
            writer.writeheader()
        writer.writerow(row)


if __name__ == '__main__':
    main()
