"""One-sided exact certificates for a uniform-in-original-exponent block bound.

For each fixed remaining level K, retain every root and the inverse entries
to mu >= cutoff. Omitted entries must have block length <= bound, so their
contributions to bound*entries - visits are nonnegative. Nonnegative partial
sums of the retained polynomial certify the full-grid bound for EVERY k>=K.
This proves only the finite range of remaining levels actually certified.
"""
import argparse
from itertools import accumulate
import json
import sys

from level_blocks import AncestorPolynomials, block_length


def certificate(level, bound=3, cutoff=None):
    if not 2 <= level <= 20 or not 1 <= bound <= 20:
        raise ValueError('expected 2<=level<=20 and 1<=bound<=20')
    states = [(mu, block_length(level, mu))
              for mu in range(3, 1 << level, 2)]
    first_bad = next((mu for mu, length in states if length > bound), None)
    if cutoff is None:
        cutoff = first_bad if first_bad is not None else (1 << level)+1
    if cutoff < 3 or cutoff % 2 == 0:
        raise ValueError('cutoff must be odd and at least three')
    if any(length > bound for mu, length in states if mu < cutoff):
        raise ValueError('cutoff would omit a negative contribution')
    maximum = max(1, (1 << level)//cutoff)
    engine = AncestorPolynomials(maximum)
    margins = [sum(bound-length for _, length in states)]
    retained = 0
    for mu, length in states:
        if mu < cutoff or length == bound:
            continue
        retained += 1
        q = (1 << level)//mu
        residue = mu*pow(1 << level, -1, engine.moduli[q]) % engine.moduli[q]
        for a in range(2, q, 2):
            v, u, inverse = engine.digits[a]
            if (1-residue) % u:
                continue
            child = ((1-residue)//u*inverse) % engine.moduli[a]
            polynomial = engine.count(a, child)
            if len(margins) < len(polynomial)+v:
                margins.extend([0]*(len(polynomial)+v-len(margins)))
            for h, count in enumerate(polynomial):
                margins[h+v] += (bound-length)*count
    while len(margins) > 1 and margins[-1] == 0:
        margins.pop()
    cumulative = list(accumulate(margins))
    engine.count.cache_clear()
    return dict(level=level, bound=bound, first_negative_state=first_bad,
                retained_state_cutoff=cutoff, maximum_ancestor_quotient=maximum,
                retained_nonzero_cost_states=retained,
                margin_coefficients=margins,
                minimum_cumulative_margin=min(cumulative),
                final_cumulative_margin=cumulative[-1],
                certificate_degree=len(margins)-1,
                all_original_exponents_certified=min(cumulative) >= 0,
                odd_input_bound_certified=min(margins) >= 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('levels', type=int, nargs='*', default=list(range(2, 15)))
    parser.add_argument('--bound', type=int, default=3)
    parser.add_argument('--cutoff', type=int)
    args = parser.parse_args()
    rows = [certificate(level, args.bound, args.cutoff) for level in args.levels]
    json.dump(dict(scope='All original exponents k>=K, only for the listed remaining levels K.',
                   certificates=rows), sys.stdout, indent=2)
    print()


if __name__ == '__main__':
    main()
