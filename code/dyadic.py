"""Exact dyadic trajectories and reproducible sampling; standard library only."""
from math import log, sqrt
from random import Random
import argparse
import csv
import sys


def v2(n):
    if n <= 0:
        raise ValueError("v2 requires a positive integer")
    return (n & -n).bit_length() - 1


def length(k, b):
    n = 1 << k
    if not 1 <= b <= n:
        raise ValueError("numerator out of range")
    result = 0
    while b:
        b = n % b
        result += 1
    return result


def trajectory(k, b):
    """Yield (m,q,next_m,reduced_numerator,valuation_gain) for each step.

    Final-step gain is included in this representation but excluded from the
    preterminal budget sums used in the paper.
    """
    n = 1 << k
    if not 1 <= b <= n:
        raise ValueError("numerator out of range")
    while b:
        q, r = divmod(n, b)
        yield b, q, r, b >> v2(b), v2(q)
        b = r


def reduced_step(k, mu):
    """One nonterminal step from the reduced dyadic state (k, odd mu)."""
    if k < 1 or mu <= 1 or mu >= (1 << k) or mu % 2 == 0:
        raise ValueError("expected 1 < odd mu < 2^k")
    q, r = divmod(1 << k, mu)
    v = v2(q)
    return k - v, r >> v


def predecessors(k, mu, max_exponent):
    """Enumerate reduced predecessor states; intended for small exact checks.

    If the target is (k,mu), write h=2^k-mu. Every predecessor is
    (k+v,h/u), where u is an odd divisor of h and h/u > 2^v*mu.
    """
    from math import isqrt
    if k < 1 or mu < 1 or mu >= (1 << k) or mu % 2 == 0:
        raise ValueError("expected 1 <= odd mu < 2^k")
    h = (1 << k) - mu
    divisors = set()
    for u in range(1, isqrt(h) + 1, 2):
        if h % u == 0:
            divisors.update((u, h // u))
    result = []
    for u in sorted(divisors):
        previous_mu = h // u
        for v in range(max_exponent - k + 1):
            if previous_mu > (mu << v):
                result.append((k + v, previous_mu))
    return sorted(result)


def sample(k, samples, seed):
    rng = Random(seed)
    n = 1 << k
    sum_l = sum_l2 = sum_gain = 0
    sum_shrink = sum_log_mu = 0.0
    longest = 0
    for _ in range(samples):
        b = rng.randrange(1, n + 1)
        steps = list(trajectory(k, b))
        ell = len(steps)
        sum_l += ell
        sum_l2 += ell * ell
        longest = max(longest, ell)
        sum_log_mu += log(steps[0][3])
        for m, q, r, mu, gain in steps[:-1]:
            sum_gain += gain
            sum_shrink += log(m) - log(r)
    mean = sum_l / samples
    variance = (sum_l2 - sum_l * mean) / (samples - 1) if samples > 1 else 0
    preterminal = sum_l - samples
    return dict(k=k, samples=samples, seed=seed, mean=mean,
                standard_error=sqrt(max(variance, 0) / samples),
                mean_over_k=mean/k, longest_sample=longest,
                mean_gain_per_preterminal=sum_gain/preterminal if preterminal else None,
                mean_shrink_per_preterminal=sum_shrink/preterminal if preterminal else None,
                budget_error=(sum_shrink+sum_gain*log(2)-sum_log_mu)/samples)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("k", nargs="+", type=int)
    parser.add_argument("--samples", type=int, default=3000)
    parser.add_argument("--seed", type=int, default=20261027)
    args = parser.parse_args()
    if min(args.k) < 2 or args.samples < 2:
        parser.error("k and sample count must be at least 2")
    writer = None
    for k in args.k:
        row = sample(k, args.samples, args.seed + k)
        if writer is None:
            writer = csv.DictWriter(sys.stdout, fieldnames=row)
            writer.writeheader()
        writer.writerow(row)
        sys.stdout.flush()


if __name__ == "__main__":
    main()
