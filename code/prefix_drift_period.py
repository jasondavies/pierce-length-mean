"""Exact periodic checks of positive drift on odd initial segments.

For a fixed numerator cap M, all remainder maps are periodic in the denominator
exponent once 2**k > M. This gives finite certificates covering every exponent,
but only the stated finite range of numerator caps.
"""
import argparse
from fractions import Fraction
import json
from math import lcm


def order_two(m):
    if m < 1 or m % 2 == 0:
        raise ValueError('expected a positive odd modulus')
    if m == 1:
        return 1
    order, residue = 1, 2 % m
    while residue != 1:
        residue = 2*residue % m
        order += 1
    return order


def rows_from_remainders(remainders, cap):
    """Yield exact odd-prefix nonterminal and positive-drift-square totals."""
    lengths = [0]*(cap+1)
    drifts = [0]*(cap+1)
    steps = squared = 0
    for b in range(1, cap+1):
        r = remainders[b]
        if r:
            gain = (r & -r).bit_length()-(b & -b).bit_length()
            lengths[b] = 1+lengths[r]
            drifts[b] = 1-gain+drifts[r]
        if b % 2:
            steps += lengths[b]
            squared += max(drifts[b], 0)**2
            yield b, steps, squared


def certificate(cap=45):
    if not 3 <= cap <= 45 or cap % 2 == 0:
        raise ValueError('certificate cap must be odd and between 3 and 45')
    period = lcm(*(order_two(m) for m in range(3, cap+1, 2)))
    stable = cap.bit_length()
    maxima = {}
    first_failure = None
    checked = 0

    def inspect(k, rows):
        nonlocal first_failure, checked
        for m, steps, square in rows:
            if m == 1:
                continue
            checked += 1
            old = maxima.get(m)
            if old is None or (steps and square*old['nonterminal_sum'] >
                               old['positive_square_sum']*steps):
                maxima[m] = dict(numerator_cap=m, exponent=k,
                                 population=(m+1)//2, nonterminal_sum=steps,
                                 positive_square_sum=square)
            if first_failure is None and square > 2*steps:
                first_failure = dict(numerator_cap=m, exponent=k,
                                     population=(m+1)//2, nonterminal_sum=steps,
                                     positive_square_sum=square)

    for k in range(1, stable):
        n = 1 << k
        inspect(k, rows_from_remainders([0]+[n % b for b in range(1, n)], n-1))
    residues = [0]+[(1 << stable) % b for b in range(1, cap+1)]
    for k in range(stable, stable+period):
        inspect(k, rows_from_remainders(residues, cap))
        residues = [0]+[(2*residues[b]) % b for b in range(1, cap+1)]
    rows = [maxima[m] for m in sorted(maxima)]
    for row in rows:
        row['ratio'] = str(Fraction(row['positive_square_sum'], row['nonterminal_sum']))
    largest = max(rows, key=lambda row: Fraction(row['positive_square_sum'], row['nonterminal_sum']))
    return dict(numerator_cap=cap, stable_from_exponent=stable,
                exponent_period=period, checked_prefixes=checked,
                first_factor_two_failure=first_failure, largest_ratio=largest,
                maxima=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cap', type=int, nargs='?', default=45)
    args = parser.parse_args()
    print(json.dumps(certificate(args.cap), indent=2))


if __name__ == '__main__':
    main()
