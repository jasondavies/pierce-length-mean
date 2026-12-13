"""Exact gcd gains and runs that leave the reduced denominator unchanged."""
import argparse
from collections import Counter
from math import prod, gcd
import json
from random import Random

from reverse_coding import primes_below
from tuned_samples import tuned


def actual(n, m):
    """Raw divisions with no denominator changes and a gcd at each state."""
    d = gcd(n, m)
    out = []
    while m:
        a, m = divmod(n, m)
        e = gcd(n, m)
        out.append((a, e // d))
        d = e
    return out


def reduced(n, m, fast=False):
    """Use integer arithmetic on the fully reduced numerators."""
    if fast:
        from flint import fmpz
        n, m = fmpz(n), fmpz(m)
    d = n.gcd(m) if fast else gcd(n, m)
    n, m = n//d, m//d
    out = []
    while m:
        a, r = divmod(n, m)
        h = n.gcd(a) if fast else gcd(n, a)
        out.append((a, int(h)))
        n, m = n//h, r//h
    assert n == 1
    return out


def omega(n, primes):
    v = 0
    for p in primes:
        if n == 1:
            break
        while n % p == 0:
            v += 1
            n //= p
    if n != 1:
        raise ValueError("insufficient prime list")
    return v


def summary(word):
    s = 0
    runs = []
    for _, h in word:
        if h == 1:
            s += 1
        elif s:
            runs.append(s)
            s = 0
    if s:
        runs.append(s)
    return dict(count=len(word), changes=len(word)-sum(runs),
                unchanged=sum(runs), longest=max(runs, default=0), runs=len(runs))


def stats(n, m, cutoff, primes, fast=False):
    word = reduced(n, m, fast)
    first = [(a, h) for a, h in word if a < cutoff]
    after = word[len(first):]
    remaining = prod(h for a, h in after)
    assert gcd(n, m) * prod(h for a, h in first) * remaining == n
    return dict(initial=summary(first), tail=summary(after), total=summary(word),
                left=omega(remaining, primes))


def collect(y, numerators, cutoff_bits, fast=False):
    n = tuned(y)
    primes = primes_below(y+1)
    size = 0
    totals = {part: Counter() for part in ["initial", "tail", "total"]}
    histograms = {part: Counter() for part in totals}
    left = 0
    for m in numerators:
        info = stats(n, m, 1 << cutoff_bits, primes, fast)
        size += 1
        left += info["left"]
        for part in totals:
            totals[part].update(info[part])
            histograms[part][str(info[part]["longest"])] += 1
    return dict(y=y, samples=size, cutoff_bits=cutoff_bits, omega_n=omega(n, primes),
                left=left, sums=totals, longest=histograms)


def report(fast=False):
    rows = []
    for y, size in [(3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (100, 5000),
                    (300, 3000), (1000, 1000), (2000, 400), (4000, 120)]:
        n = tuned(y)
        bits = 3 * y * 1442695040888963 // (4 * 10**15)
        if size:
            rng = Random(20261212 + y)
            inputs = (rng.randrange(1, n+1) for _ in range(size))
        else:
            inputs = range(1, n+1)
        row = collect(y, inputs, bits, fast)
        row['seed'] = 20261212 + y if size else None
        rows.append(row)
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fast", action="store_true", help="use python-flint integers")
    args = parser.parse_args()
    print(json.dumps(report(args.fast), sort_keys=True, indent=2))
