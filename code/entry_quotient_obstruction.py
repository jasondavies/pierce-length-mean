"""Actual entry-quotient groups with unbounded conditional block means.

The small counterexample is enumerated literally and by inverse counts.
The general certificates isolate one physical predecessor by lifting the
denominator exponent through a checked odd multiplicative-order period.
Large lifted powers of two need not be materialized.
"""
from collections import Counter
from math import lcm
import json

from dyadic_hankel import dyadic_in_cylinder
from level_blocks import block_length
from odd_visit_weights import OddVisitWeights
from visit_spectral import factorization


def block_states(exponent, numerator):
    """Odd states at nonterminal visits of the first block; modular arithmetic."""
    if exponent < 2 or numerator < 3 or numerator % 2 == 0:
        raise ValueError('expected a nonterminal odd dyadic state')
    if numerator.bit_length() > exponent:
        raise ValueError('numerator must be smaller than its power-of-two denominator')
    states = []
    while numerator > 1:
        states.append(numerator)
        remainder = pow(2, exponent, numerator)
        if remainder % 2 == 0:
            break
        numerator = remainder
    return tuple(states)


def order_two_fast(modulus):
    if modulus < 1 or modulus % 2 == 0:
        raise ValueError('expected a positive odd modulus')
    if modulus == 1:
        return 1
    phi = modulus
    for p, _ in factorization(modulus):
        phi = phi//p*(p-1)
    order = phi
    for p, _ in factorization(phi):
        while order % p == 0 and pow(2, order//p, modulus) == 1:
            order //= p
    return order


def isolated_entry(base_exponent, numerator):
    base = 1 << base_exponent
    if 3*numerator >= base:
        raise ValueError('the target must lie strictly below one third')
    states = block_states(base_exponent, numerator)
    parent = base-numerator
    moduli = (parent,)+states
    period = lcm(*(order_two_fast(m) for m in moduli))
    # 2^(K+1)>parent*(parent+1) ensures a unique quotient predecessor.
    minimum_k = (parent*(parent+1)).bit_length()-1
    multiplier = max(1, (minimum_k-base_exponent+period-1)//period)
    remaining = base_exponent+multiplier*period
    original = remaining+1
    assert original >= (parent*(parent+1)).bit_length()
    assert parent > 2*numerator
    assert all(pow(2, period, m) == 1 for m in moduli)
    assert pow(2, original, parent) == 2*numerator
    assert block_states(remaining, numerator) == states
    return dict(base_exponent=base_exponent, target_odd_numerator=numerator,
                block_states=list(states), conditional_block_mean=len(states),
                odd_predecessor=parent, exponent_period=period,
                congruence_modulus=lcm(*moduli), remaining_exponent=remaining,
                original_exponent=original, entry_quotient_valuation=1,
                entry_quotient_formula=f'2*(2^{remaining}-{numerator})/{parent}',
                unique_predecessor_threshold=parent*(parent+1))


def literal_group(original, remaining, entry_quotient, odd_only=False):
    if not 2 <= remaining < original <= 20 or entry_quotient < 2 or entry_quotient % 2:
        raise ValueError('expected an even entry quotient and 2<=K<H<=20')
    n = 1 << original
    histogram, parents = Counter(), Counter()
    for b in range(1, n+1, 2 if odd_only else 1):
        state = b
        while state:
            quotient, remainder = divmod(n, state)
            if quotient == entry_quotient and remainder:
                level = original-((remainder & -remainder).bit_length()-1)
                if level == remaining:
                    mu = remainder//(remainder & -remainder)
                    if mu > 1:
                        histogram[block_length(level, mu)] += 1
                        parents[state] += 1
            state = remainder
    return dict(sorted(histogram.items())), dict(sorted(parents.items()))


def small_counterexample():
    original, remaining, quotient = 17, 14, 200
    histogram, parents = literal_group(original, remaining, quotient)
    n = 1 << original
    engine = OddVisitWeights(quotient)
    inverse = {}
    for parent in range(n//(quotient+1)+1, n//quotient+1):
        remainder = n-quotient*parent
        if not remainder or original-((remainder & -remainder).bit_length()-1) != remaining:
            continue
        assert parent % 2
        residue = parent*pow(n, -1, engine.moduli[quotient]) % engine.moduli[quotient]
        inverse[parent] = engine.count(quotient, residue, 0)
    assert inverse == parents == {653: 58, 655: 10}
    assert histogram == {1: 10, 4: 58}
    engine.count.cache_clear()
    return dict(original_exponent=original, remaining_exponent=remaining,
                entry_quotient=quotient, parents=parents, histogram=histogram,
                entries=sum(histogram.values()),
                nonterminal_visits=sum(j*count for j, count in histogram.items()),
                conditional_mean='121/34',
                scope='Identical for full-grid and odd-input entry laws.')


def report():
    family = []
    for requested in range(2, 8):
        word = list(range(3, 2*requested+3, 2))
        exponent, numerator = dyadic_in_cylinder(word)
        row = isolated_entry(exponent, numerator)
        assert row['conditional_block_mean'] >= requested
        family.append(dict(requested_minimum=requested, odd_quotient_prefix=word, **row))
    return dict(small_counterexample=small_counterexample(),
                isolated_family=family,
                scope='Conditional on the exact last even quotient; no aggregate mean counterexample.')


if __name__ == '__main__':
    print(json.dumps(report(), indent=2))
