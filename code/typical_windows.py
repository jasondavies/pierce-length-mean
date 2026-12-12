"""Finite checks of triple density integrals and reverse choices.

The optional empirical cutoffs exercise the switch between a single
interval and three intervals.  They are not the asymptotic thresholds.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import json
from math import gcd, lcm, prod

from group_count import guard, odd, prime_parts
from reverse_coding import affine, prefix
from windows import density, odd_grid, period_phase, subsets, valuation


def joint(words, small=None):
    classes = []
    for word in words:
        p, c = period_phase(word)
        if small is not None:
            p = prod(odd(prime_parts(a, small)[0]) for a in word)
        classes.append((p, c))
    if any((c-d) % gcd(p, q) for p, c in classes for q, d in classes):
        return 0
    return prod(p for p, _ in classes)//lcm(*(p for p, _ in classes))


def suffix_labels(words, z):
    labels = Counter()
    for w in words:
        for i, a in enumerate(w):
            for p in prime_parts(a, z)[1]:
                labels[p, w[i+1:]] += 1
    return labels


def rough_tree(words, z):
    parts = [prod(prime_parts(w[-1], z)[1]) for w in words if w]
    result = prod(parts)//lcm(*parts)
    by_last = defaultdict(list)
    for w in words:
        if w:
            by_last[w[-1]].append(w[:-1])
    for child in by_last.values():
        if len(child) >= 2:
            result *= rough_tree(child, z)
    return result


def compare_kernels(lo, hi, z):
    words = [w for w in subsets(lo, hi) if guard(w, z)]
    counts = Counter()
    for group in product(words, repeat=3):
        labels = suffix_labels(group, z)
        tree = rough_tree(group, z)
        assert tree == prod(p**(h-1) for (p, _), h in labels.items())
        reduced = tree*joint(group, small=z)
        exact = joint(group)
        distinct = Counter(p for p, _ in labels)
        mismatch = any(n > 1 for n in distinct.values())
        if not mismatch:
            assert reduced == exact
        if exact and reduced != exact:
            assert mismatch and exact >= reduced*(z+1)
        if mismatch and reduced != exact:
            counts['unaligned_changed'] += 1
        elif mismatch:
            counts['unaligned_same'] += 1
        else:
            counts['aligned'] += 1
        if any(h == 3 for h in labels.values()):
            counts['three_at_one_label'] += 1
    return dict(lo=lo, hi=hi, z=z, words=len(words), triples=len(words)**3,
                counts=dict(sorted(counts.items())))


def contrast_moment(lo, begin, reset, hi, z):
    """Contrast of the short densities at a long endpoint, by two methods."""
    long = {w: Q(lo, hi*prod(w)) for w in subsets(lo, hi) if guard(w, z)}
    contrast = Counter()
    for w in subsets(begin, hi):
        if not guard(w, z):
            continue
        mass = Q(begin, hi*prod(w))
        contrast[w] += mass
        contrast[tuple(a for a in w if a >= reset)] -= mass
    contrast = {w: p for w, p in contrast.items() if p}
    m = lcm(*(period_phase(w)[0] for w in long))
    total = Q()
    for x in range(m):
        prior = sum(p*density(w, x) for w, p in long.items())
        change = sum(p*density(w, x) for w, p in contrast.items())
        total += prior*change*change
    total /= m
    by_words = sum(p*q*r*joint((a, b, c)) for a, p in long.items()
                   for b, q in contrast.items() for c, r in contrast.items())
    assert by_words == total
    return dict(cutoffs=[lo, begin, reset, hi], z=z, period=m,
                terms=len(long)*len(contrast)**2, square=str(total))


@lru_cache(None)
def choices(lo, hi, n, endpoint):
    """All residue-compatible words. Some are impossible on this precise grid."""
    table = {}
    for word in subsets(lo, hi):
        m, c = period_phase(word)
        if (endpoint-n*c) % m == 0:
            table[word] = Q(1, 1 << valuation(word))
    return table


def short_density(lo, hi, n, endpoint):
    return Q(lo, hi)*sum(choices(lo, hi, n, endpoint).values())


def switching(k, cutoffs, threshold):
    n = 1 << k
    h = len(cutoffs)-1
    paths = 0
    switched = 0
    both = 0
    sums = defaultdict(Q)
    counts = Counter()
    for b in odd_grid(n, cutoffs[0]):
        word, states = prefix(n, b, cutoffs[-1])
        if not states[-1]:
            continue
        paths += 1
        endpoints = [states[sum(a < r for a in word)] for r in cutoffs]
        values = [short_density(cutoffs[max(0, i-3)], r, n, endpoints[i])
                  for i, r in enumerate(cutoffs)]
        small = tuple(i for i, f in enumerate(values) if i >= 4 and f < threshold)
        i, weight, product_ratios = h, Q(1), Q(1)
        jump_sizes = set()
        while i:
            j = i-3 if i in small else i-1
            jump_sizes.add(i-j)
            lo, hi = cutoffs[j], cutoffs[i]
            last = tuple(a for a in word if lo <= a < hi)
            start = lo if i in small else cutoffs[max(0, i-4)]
            options = choices(start, hi, n, endpoints[i])
            chosen = sum(q for v, q in options.items()
                         if tuple(a for a in v if a >= lo) == last)
            prior = Q(1) if i in small else values[j]
            assert chosen == Q(lo, start*(1 << valuation(last)))*prior
            norm = sum(options.values())
            g = Q(start, hi)*norm
            ratio = chosen/norm
            assert ratio == Q(lo, hi*(1 << valuation(last)))*prior/g
            weight *= ratio
            product_ratios *= g/values[i]
            if i in small:
                product_ratios *= values[j]
            i = j
        assert weight*values[h]*product_ratios == Q(cutoffs[0], cutoffs[-1]*(1 << valuation(word)))
        switched += int(3 in jump_sizes)
        both += int(len(jump_sizes) > 1)
        key = endpoints[-1], small
        sums[key] += weight
        counts[key] += 1
    assert all(0 < mass <= 1 for mass in sums.values())
    return dict(k=k, cutoffs=list(cutoffs), threshold=str(threshold),
                nonterminal=paths, used_triple=switched, used_both=both,
                max_paths=max(counts.values()), max_total_weight=str(max(sums.values())))


def report():
    return dict(scope="Exact small-grid identities. The switching threshold is illustrative.",
                triple=compare_kernels(5, 10, 3),
                contrast=contrast_moment(2, 4, 6, 8, 3),
                reverse=switching(12, (2, 3, 4, 5, 6, 7, 8, 9, 10), Q(4, 5)))


if __name__ == '__main__':
    print(json.dumps(report(), indent=2))
