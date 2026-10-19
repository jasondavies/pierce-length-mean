"""Denominators where the random model of Section 6 fails (paper, Section 6, "Limits of the model").

For each denominator: exact factorization by trial division (so "prime" is proved), the sampled
mean of L(b, a) over 3000 uniform 1 <= b < a with its standard error, the model mean E(a)
(2000 samples), and the ratio mean / ln a. The last row is an exact mean over all b.

Usage: python3 model_failures.py > ../data/model_failures.txt
"""
import math, random
from math import lcm
import pierce_length_mean as pm

def lcm_upto(n):
    a = 1
    for k in range(1, n + 1): a = lcm(a, k)
    return a

def first_prime(start, step, count):
    """The first `count` primes among start, start + step, start + 2 step, ... (trial division)."""
    out, x = [], start
    while len(out) < count:
        if pm.factor(x) == {x: 1}: out.append(x)
        x += step
    return out

def sampled(a, S, rng):
    xs = [pm.L(a, rng.randrange(1, a)) for _ in range(S)]
    m = sum(xs) / S
    return m, math.sqrt(sum((x - m) ** 2 for x in xs) / (S - 1) / S)

def fmt_factors(f):
    return " * ".join(str(p) if k == 1 else f"{p}^{k}" for p, k in sorted(f.items()))

def main():
    rng = random.Random(20261016)
    L20 = lcm_upto(20)
    rows = [(f"lcm(1..{n}) - 1", lcm_upto(n) - 1) for n in (30, 40)]
    rows += [(f"prime = -1 mod lcm(1..20)", p) for p in first_prime(5000 * L20 - 1, L20, 2)]
    rows += [(f"prime = +1 mod lcm(1..20)", p) for p in first_prime(5000 * L20 + 1, L20, 2)]
    rows += [(f"prime (generic)", p) for p in first_prime(5000 * L20 + 12345, 2, 2)]
    for label, a in rows:
        f = pm.factor(a)
        m, se = sampled(a, 3000, rng)
        e = pm.model(f, 2000, rng)
        fs = fmt_factors(f)
        print(f"{label:>26} | a = {a} = {fs} | ln a {math.log(a):6.1f} | mean {m:7.2f} ± {se:4.2f} | "
              f"model {e:7.2f} | mean/ln a {m / math.log(a):5.3f}", flush=True)
    a = 35279
    q = sum(pm.L(a, b) for b in range(1, a + 1)) / a
    e = pm.model(pm.factor(a), 2000, rng)
    print(f"{'exact, all b <= a':>26} | a = {a} = {fmt_factors(pm.factor(a))} | "
          f"ln a {math.log(a):6.1f} | mean {q:7.2f} (exact) | model {e:7.2f} | mean/ln a {q / math.log(a):5.3f}")

if __name__ == '__main__':
    main()
