"""Sharp powers of two in Hankel invariants of actual dyadic trajectories.

Local integer moment recurrences compute the invariant. The test module checks
it independently against the positive tail measure from Davies (2026).
"""
from fractions import Fraction
from math import comb
import argparse
import json


def orbit(k, numerator):
    if k < 1 or not 1 <= numerator < 1 << k:
        raise ValueError('expected a proper positive dyadic numerator')
    n = 1 << k
    remainders, quotients = [], []
    while numerator:
        remainders.append(numerator)
        q, numerator = divmod(n, numerator)
        quotients.append(q)
    return remainders, quotients


def determinant(matrix):
    """Integer determinant by fraction-free elimination with row pivoting."""
    a = [row[:] for row in matrix]
    size = len(a)
    previous = sign = 1
    for j in range(size-1):
        pivot = next((i for i in range(j, size) if a[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            sign = -sign
        p = a[j][j]
        for i in range(j+1, size):
            for l in range(j+1, size):
                numerator = p*a[i][l]-a[i][j]*a[j][l]
                value, remainder = divmod(numerator, previous)
                if remainder:
                    raise ArithmeticError('nonexact fraction-free division')
                a[i][l] = value
            a[i][j] = 0
        previous = p
    return sign*a[-1][-1]


def probability_moments(quotients, order):
    """Integer moments of the positive probability measure at the first state."""
    moments = [1]+[0]*order  # terminal measure is concentrated at zero
    for i in range(len(quotients)-2, -1, -1):
        increment = quotients[i+1]-quotients[i]
        moments = [1]+[sum(comb(s,t)*increment**(s-t)*moments[t]
                           for t in range(s+1)) for s in range(order)]
    return moments


def invariant(k, numerator, rank):
    remainders, quotients = orbit(k, numerator)
    if not 1 <= rank <= len(remainders):
        raise ValueError('rank exceeds the number of positive states')
    if rank == 1:
        return numerator
    n = 1 << k
    moments = probability_moments(quotients, 2*rank-3)
    first_row = [numerator]
    for j in range(rank-1):
        first_row.append(n*moments[j]-quotients[0]*first_row[-1])
    matrix = [first_row]+[[moments[i+j-1] for j in range(rank)]
                          for i in range(1, rank)]
    return determinant(matrix)


def odd_word(rank):
    if rank < 2:
        raise ValueError('rank must be at least two')
    size = rank-1
    binary = [int(j in (0, size-1)) for j in range(2*size-1)]
    word = [1]
    for left, right in zip(binary, binary[1:]):
        word.append(word[-1]+(2 if left != right else 4))
    return word


def dyadic_in_cylinder(word):
    endpoints = [Fraction(0), Fraction(1, word[-1]+1)]
    for q in reversed(word):
        endpoints = [(1-x)/q for x in endpoints]
    low, high = sorted(endpoints)
    k = 2
    while True:
        n = 1 << k
        numerator = (low*n).__floor__()+1
        if numerator % 2 == 0:
            numerator += 1
        if Fraction(numerator,n) < high:
            return k, numerator
        k += 1


def witnesses(max_rank=10):
    rows = []
    for rank in range(2, max_rank+1):
        word = odd_word(rank)
        k, numerator = dyadic_in_cylinder(word)
        remainders, quotients = orbit(k, numerator)
        assert quotients[:len(word)] == word
        value = invariant(k, numerator, rank)
        assert value > 0 and (value & -value) == 1 << (rank-1)
        rows.append(dict(rank=rank, exponent=k, numerator=numerator,
                         odd_quotient_prefix=word,
                         initial_remainders=remainders[:2*rank-2],
                         invariant=value, valuation=rank-1))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('max_rank', type=int, nargs='?', default=10)
    args = parser.parse_args()
    if not 2 <= args.max_rank <= 20:
        parser.error('max_rank must be between 2 and 20')
    print(json.dumps(witnesses(args.max_rank), indent=2))


if __name__ == '__main__':
    main()
