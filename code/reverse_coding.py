"""Finite checks for the reverse-prefix argument in research/drafts/sections/reverse-coding.tex.

All reported probabilities and path weights are exact fractions. The checks
exercise the finite counting lemmas. The asymptotic result uses their proofs.
"""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import json
from math import prod
import sys


@lru_cache(None)
def primes_below(bound):
    primes = []
    for value in range(2, bound):
        if all(value % p for p in primes if p*p <= value):
            primes.append(value)
    return tuple(primes)


def affine(word):
    product, phase = 1, 0
    for digit in word:
        product *= digit
        phase = 1-digit*phase
    return product, phase


def words(cutoff):
    for size in range(cutoff):
        yield from combinations(range(1, cutoff), size)


def prefix(n, start, cutoff):
    """Record the digits below the cutoff and every positive or zero endpoint."""
    state = start
    digits, states = [], [state]
    while state and n//state < cutoff:
        digit, state = divmod(n, state)
        digits.append(digit)
        states.append(state)
    return tuple(digits), tuple(states)


def digit_parts(n, digit):
    supported, squarefree, repeated = 1, 1, 1
    rest = digit
    for p in primes_below(digit+1):
        if rest % p:
            continue
        if n % p == 0:
            while rest % p == 0:
                supported *= p
                rest //= p
        else:
            squarefree *= p
            rest //= p
            while rest % p == 0:
                repeated *= p
                rest //= p
    assert rest == 1 and digit == supported*squarefree*repeated
    return supported, squarefree, repeated


def reverse_weight(n, cutoff, endpoint, digit):
    if not (0 < endpoint < n and 1 <= digit < cutoff and
            (n-endpoint) % digit == 0 and (n-endpoint)//digit > endpoint):
        raise ValueError('expected a valid reverse edge')
    eligible = sum(n % p != 0 and (n-endpoint) % p == 0 for p in primes_below(cutoff))
    supported, _, repeated = digit_parts(n, digit)
    return Fraction(1, (1 << (eligible+2))*(supported*repeated)**2)


def reverse_edges(n, cutoff, endpoint):
    for digit in range(1, min(cutoff, n//endpoint)):
        parent, remainder = divmod(n-endpoint, digit)
        if not remainder and parent > endpoint:
            yield parent, digit


def reverse_paths(n, cutoff, endpoint, length):
    """All positive starts at fixed depth, reconstructed without forward orbits."""
    if length == 0:
        yield endpoint, Fraction(1)
        return
    for parent, digit in reverse_edges(n, cutoff, endpoint):
        edge = reverse_weight(n, cutoff, endpoint, digit)
        for start, weight in reverse_paths(n, cutoff, parent, length-1):
            yield start, edge*weight


def word_from_endpoint(n, word, endpoint):
    """Invert all digits, testing the exact left/right endpoint decisions."""
    current = endpoint
    for a in reversed(word):
        parent, remainder = divmod(n-current, a)
        if remainder or not 0 <= current < parent:
            return None
        current = parent
    return current


def phase_probabilities(cutoff):
    """Exact finite-word probabilities for forced prime factors."""
    probabilities = {p: Fraction(0) for p in primes_below(cutoff)}
    mass = Fraction(0)
    for word in words(cutoff):
        product, phase = affine(word)
        weight = Fraction(1, cutoff*product)
        mass += weight
        for p in probabilities:
            if product % p == 0 and phase % p == 0:
                probabilities[p] += weight
    assert mass == 1
    return probabilities


def grid_check(n, cutoff):
    by_endpoint = defaultdict(dict)
    by_word = defaultdict(list)
    terminal = 0
    open_count = 0
    short_word_count = 0
    for start in range(1, n+1):
        word, states = prefix(n, start, cutoff)
        endpoint = states[-1]
        product, phase = affine(word)
        assert endpoint == n*phase + (-1)**len(word)*product*start
        if not endpoint:
            terminal += 1
            continue
        assert endpoint*cutoff <= n
        by_word[word].append(start)
        if product*cutoff**3 <= n:
            short_word_count += 1
        if endpoint*cutoff < n:
            open_count += 1
        weight = prod((reverse_weight(n, cutoff, r, a)
                       for r, a in zip(states[1:], word)), start=Fraction(1))
        by_endpoint[endpoint, len(word)][start] = weight
    for word, starts in by_word.items():
        product, _ = affine(word)
        assert starts[-1]-starts[0]+1 == len(starts)
        assert abs(len(starts)-Fraction(n, cutoff*product)) <= 2
    max_mass = Fraction(0)
    max_count = 0
    for (endpoint, length), actual in by_endpoint.items():
        total = sum(actual.values(), Fraction())
        assert total <= 1
        if length:
            max_mass = max(total, max_mass)
            max_count = max(len(actual), max_count)
        # Reverse paths need the same final cutoff, already true for this endpoint.
        inverse = list(reverse_paths(n, cutoff, endpoint, length))
        assert len(inverse) == len(actual) and dict(inverse) == actual
    return dict(denominator=n, cutoff=cutoff, terminal_before_cutoff=terminal,
                positive_interior=open_count, positive_boundary=n-terminal-open_count,
                positive_words=len(by_word), starts_in_long_cylinders=short_word_count,
                positive_endpoint_depth_pairs=len(by_endpoint),
                largest_nonempty_fibre=max_count,
                largest_positive_depth_weight_sum=str(max_mass))


def report():
    phases = []
    for cutoff in (6, 10, 14, 18):
        row = phase_probabilities(cutoff)
        assert all(p*prob <= 8 for p, prob in row.items())
        phases.append(dict(cutoff=cutoff, probabilities={str(p): str(v) for p, v in row.items()}))
    return dict(scope='Finite identities and weight bounds only. See the proof for asymptotic claims.',
                forced_primes=phases,
                grids=[grid_check(n, r) for n, r in ((128, 8), (256, 12), (4096, 8),
                                                     (8192, 16), (5040, 12), (5003, 12))])


if __name__ == '__main__':
    json.dump(report(), sys.stdout, indent=2)
    print()
