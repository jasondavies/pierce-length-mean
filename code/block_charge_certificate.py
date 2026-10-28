"""Exact one-sided certificates for visits charged to incoming exponent drops.

The first nonterminal block has charge one. Every later block has charge
v_2(a), where a is its incoming even quotient. These charges telescope to
at most k-1 on a trajectory with original exponent k. A bound uniform in
ALL remaining levels is still needed to infer a linear upper mean bound.
"""
import argparse
from itertools import accumulate
import json
import sys

from level_blocks import AncestorPolynomials


def initial_lengths(level):
    """Ascending-state dynamic program; index mu//2 stores J_K(mu)."""
    n = 1 << level
    lengths = [0]*(n//2)
    for mu in range(3, n, 2):
        remainder = n % mu
        lengths[mu//2] = 1 + (lengths[remainder//2] if remainder % 2 else 0)
    return lengths


def certificate(level, bound=3, cutoff=None):
    if not 2 <= level <= 20 or not 1 <= bound <= 20:
        raise ValueError('expected 2<=level<=20 and 1<=bound<=20')
    n = 1 << level
    lengths = initial_lengths(level)
    largest_negative = 0
    negative_branches = 0
    for mu in range(3, n, 2):
        length = lengths[mu//2]
        if length <= bound:
            continue
        for a in range(2, n//mu, 2):
            v = (a & -a).bit_length()-1
            if bound*v < length and (n-mu) % (a >> v) == 0:
                largest_negative = max(largest_negative, a)
                negative_branches += 1
    if cutoff is None:
        cutoff = largest_negative
    if cutoff < 0 or cutoff % 2 or cutoff >= n//3:
        raise ValueError('cutoff must be even, nonnegative, and below floor(2^K/3)')
    if cutoff < largest_negative:
        raise ValueError('cutoff would omit a negative contribution')

    # All retained branches use a<=cutoff. The common modulus suffices:
    # oddpart(a)*M[a] divides M[a+1], which divides M[cutoff+1].
    engine = AncestorPolynomials(cutoff+1)
    modulus = engine.moduli[cutoff+1]
    inverse_n = pow(n, -1, modulus)
    margins = [sum(bound-lengths[mu//2] for mu in range(3, n, 2))]
    for mu in range(3, n, 2):
        length = lengths[mu//2]
        q = n//mu
        residue = mu*inverse_n % modulus
        for a in range(2, min(q, cutoff+1), 2):
            v, u, inverse_two = engine.digits[a]
            cost = bound*v-length
            if not cost or (1-residue) % u:
                continue
            child = ((1-residue)//u*inverse_two) % engine.moduli[a]
            polynomial = engine.count(a, child)
            if len(margins) < len(polynomial)+v:
                margins.extend([0]*(len(polynomial)+v-len(margins)))
            for h, count in enumerate(polynomial):
                margins[h+v] += cost*count
    engine.count.cache_clear()
    while len(margins) > 1 and margins[-1] == 0:
        margins.pop()
    cumulative = list(accumulate(margins))
    return dict(level=level, bound=bound,
                largest_negative_entry_quotient=largest_negative,
                negative_entry_branches=negative_branches,
                retained_entry_quotient_cutoff=cutoff,
                maximum_ancestor_quotient=cutoff+1,
                margin_coefficients=margins,
                minimum_coefficient=min(margins),
                minimum_cumulative_margin=min(cumulative),
                final_cumulative_margin=cumulative[-1],
                certificate_degree=len(margins)-1,
                all_original_exponents_certified=min(cumulative) >= 0,
                odd_input_bound_certified=min(margins) >= 0)


def saved_requests():
    return ([(level, 3, None) for level in range(2, 16)]
            + [(12, 3, 56), (16, 4, None), (17, 6, None), (18, 6, None)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('levels', type=int, nargs='*')
    parser.add_argument('--bound', type=int, default=3)
    parser.add_argument('--cutoff', type=int)
    args = parser.parse_args()
    requests = ([(level, args.bound, args.cutoff) for level in args.levels]
                if args.levels else saved_requests())
    rows = [certificate(*request) for request in requests]
    json.dump(dict(scope='All original exponents, only at the listed remaining levels. '
                        'These bound visits by incoming-exponent charge, not by entry count.',
                   certificates=rows), sys.stdout, indent=2)
    print()


if __name__ == '__main__':
    main()
