"""Finite tests for the group comparison and the dyadic restart.

All arithmetic is integral or rational. The small windows test the
congruences, not the sizes of the asymptotic parameters.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import json
from math import gcd, lcm, prod

from reverse_coding import affine, prefix, primes_below, reverse_edges, word_from_endpoint


def odd(n):
    return n//(n & -n)


@lru_cache(None)
def prime_parts(a, z):
    """The large factors are listed with multiplicity."""
    large = []
    for p in primes_below(a+1):
        if p > z:
            while a % p == 0:
                a //= p
                large.append(p)
    return a, tuple(large)


@lru_cache(None)
def guard(word, z):
    used = set()
    phase = 0
    for digit in word:
        phase = 1-digit*phase
        for p in prime_parts(digit, z)[1]:
            if p in used:
                return False
            used.add(p)
        if any(phase % p == 0 for p in used):
            return False
    return True


def eligible(word, z):
    # Only the qualitative integer hypotheses used by the two cases.
    return guard(word, z) and all(prime_parts(digit, z)[1] for digit in word)


def large_set(word, z):
    return {p for a in word for p in prime_parts(a, z)[1]}


def replace_prime(word, q, other):
    return tuple(a//q*other if a % q == 0 else a for a in word)


def analyze(true_word, competitor, z):
    """The words stop at the two respective differing digits."""
    a, b = true_word[-1], competitor[-1]
    assert a != b
    alpha, beta = true_word[:-1], competitor[:-1]
    p0, c = affine(alpha)
    d0, e = affine(beta)
    g = gcd(a*p0, odd(b*d0))
    if (a*c-b*e) % g:
        return None
    first = large_set(alpha, z)
    second = large_set(beta, z)
    assert all(b % p for p in first) and all(a % p for p in second)
    common = sorted(first & second)
    if not common:
        u, v = a//gcd(a, b), b//gcd(a, b)
        h = gcd(u, odd(d0))
        assert e % h == 0 and not prime_parts(h, z)[1]
        modulus = odd(v*d0)//h
        # Input to the differing digit and original start have different moduli.
        assert modulus == odd(b*d0)//gcd(a, odd(b*d0))
        assert modulus//gcd(modulus, p0) == odd(b*d0)//g
        smooth = prod(prime_parts(j, z)[0] for j in (v, *beta))
        smooth = odd(smooth)//h
        assert modulus % smooth == 0 and gcd(modulus//smooth, p0) == 1
        x0 = (v*(e//h)*pow(u//h, -1, modulus)) % modulus
        assert (u*x0-v*e) % (modulus*h) == 0
        overlap = gcd(x0-1, smooth)
        assert gcd(v, overlap) == 1
        assert (u-v*e) % (h*overlap) == 0
        if beta:
            _, prior_phase = affine(beta[:-1])
            assert gcd(v*prior_phase, h*overlap) <= gcd(overlap, abs(u-v))
        return 'disjoint', dict(h=h, modulus=modulus, overlap=overlap)

    for p in common:
        if alpha[-1] % p == 0 and beta[-1] % p == 0:
            assert (a-b) % p == 0
            return 'both_last', dict(p=p)

    at_end = [p for p in common if (alpha[-1]*beta[-1]) % p == 0]
    p = (at_end or common)[0]
    vary_true = bool(alpha[-1] % p)
    moving, fixed = (alpha, beta) if vary_true else (beta, alpha)
    q = prime_parts(moving[-1], z)[1][0]
    shared = q in common
    assert q != p and a*b % q and (not shared or fixed[-1] % p == 0)
    # Vary q in every occurrence while retaining the order of the positions.
    def mismatch(var):
        return (a*affine(replace_prime(alpha, q, var))[1]
                - b*affine(replace_prime(beta, q, var))[1]) % p
    intercept = mismatch(0)
    slope = (mismatch(1)-intercept) % p
    assert slope != 0
    solution = (-intercept*pow(slope, -1, p)) % p
    assert solution == q % p
    assert [t for t in range(p) if mismatch(t) == 0] == [solution]
    label = 'shared_variable' if shared else 'single_variable' if at_end else 'neither_last'
    return label, dict(p=p, q=q, vary_true=vary_true, solution=solution)


def actual_pair(left, right, cutoff):
    """Construct a common positive endpoint by the Chinese remainder theorem."""
    lp, lc = affine(left)
    rp, rc = affine(right)
    g = gcd(odd(lp), odd(rp))
    assert (lc-rc) % g == 0
    modulus = lcm(lp, rp)
    exponent = (cutoff*modulus).bit_length()
    n = 1 << exponent
    shared = gcd(lp, rp)
    t = ((n*(rc-lc)//shared)*pow(lp//shared, -1, rp//shared)) % (rp//shared)
    r = (n*lc+lp*t) % modulus or modulus
    assert 0 < r*cutoff < n
    starts = []
    for word in (left, right):
        start = word_from_endpoint(n, word, r)
        assert start and prefix(n, start, cutoff)[0] == word
        starts.append(start)
    return dict(k=exponent, endpoint=r, starts=starts)


def pair_checks(lo, hi, z, length):
    digits = [a for a in range(lo, hi) if prime_parts(a, z)[1]]
    groups = [w for w in combinations(digits, length) if eligible(w, z)]
    counts, examples = Counter(), {}
    for left in groups:
        for right in groups:
            if left[-1] == right[-1]:
                continue
            result = analyze(left, right, z)
            if result is None:
                counts['incompatible'] += 1
                continue
            kind, details = result
            counts[kind] += 1
            if kind not in examples:
                examples[kind] = dict(left=list(left), right=list(right),
                                      **details, **actual_pair(left, right, hi))
    return dict(lo=lo, hi=hi, z=z, length=length, words=len(groups),
                counts=dict(sorted(counts.items())), examples=examples)


def walk_back(n, end, lo, hi, length):
    if length == 0:
        yield (), end
        return
    for m, a in reverse_edges(n, hi, end):
        if a >= lo:
            for word, b in walk_back(n, m, lo, a, length-1):
                yield word+(a,), b


def grid(k, lo, hi, restart_cutoff, z):
    n = 1 << k
    by_end = defaultdict(dict)
    restarts = Counter()
    for b in range(1, n+1):
        word, states = prefix(n, b, hi)
        r = states[-1]
        if not r:
            continue
        # Extract the exact continuation after dividing out the digit valuation.
        e = sum((a & -a).bit_length()-1 for a in word)
        assert e < k and r % (1 << e) == 0
        after, vals = prefix(n, r, restart_cutoff)
        reduced, small = prefix(n >> e, r >> e, restart_cutoff)
        assert after == reduced and vals == tuple(x << e for x in small)
        restarts[e] += 1
        if b*lo <= n and eligible(word, z):
            by_end[r, len(word)][word] = b
    mass, largest, pairs = defaultdict(Fraction), 0, 0
    maxlen = hi-lo
    for (r, length), actual in by_end.items():
        inverse = {w: b for w, b in walk_back(n, r, lo, hi, length) if eligible(w, z)}
        assert actual == inverse
        mass[r] += sum(Fraction(1, (maxlen+1)*len(inverse)) for _ in inverse)
        largest = max(largest, len(inverse))
        for left in actual:
            for right in actual:
                if left == right:
                    continue
                j = length
                while left[j-1] == right[j-1]:
                    j -= 1
                assert analyze(left[:j], right[:j], z) is not None
                pairs += 1
    assert max(mass.values()) <= 1
    return dict(k=k, lo=lo, hi=hi, restart_cutoff=restart_cutoff, z=z,
                checked_restarts=sum(restarts.values()), largest_e=max(restarts),
                max_word_count=largest, ordered_collisions=pairs, max_weight=str(max(mass.values())))


def report():
    return dict(scope='Qualitative guard and congruence checks with small finite cutoffs.',
                grid_checks=[grid(12, 5, 28, 100, 3), grid(16, 5, 40, 1024, 3)],
                compatible_pairs=[pair_checks(5, 22, 3, 2), pair_checks(5, 22, 3, 3)])


if __name__ == '__main__':
    print(json.dumps(report(), indent=2))
