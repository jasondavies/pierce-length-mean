"""Mean Pierce length L(a,b) over b (fixed denominator a): sampled truth vs the arithmetic Pierce model.

L(a,b) = number of positive terms of m_1 = b, m_{i+1} = a mod m_i (Erdos-Shallit's P(b,a)).

Model (Section 6 of the paper): mu = m/gcd(m,a), A = a/gcd(m,a). Each step: ln mu drops by an Exp(1)
variable (the Pierce shrink) plus v_p*ln p for each p | A, where v_p is the p-adic valuation of
a "random" digit (P(v_p >= j) = p^-j), capped by the remaining exponent of p in A (depletion).
Step 1 uses the gcd of b with a in the same way. L = number of steps until mu = 1.

Usage: python3 pierce_mean.py FAMILY [samples]
  FAMILY in: lcm, hcn, tuned, primes, pow2, shcn_model
"""
import sys, random, math
from math import lcm

def L(a, b):
    m, n = b, 0
    while m > 0:
        n += 1; m = a % m
    return n

def primes(y):
    s = bytearray([1]) * (y + 1); s[0] = s[1] = 0
    for i in range(2, int(y ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(y + 1) if s[i]]

def factor(n):
    f = {}; p = 2
    while p * p <= n:
        while n % p == 0: f[p] = f.get(p, 0) + 1; n //= p
        p += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

def value(f):
    a = 1
    for p, e in f.items(): a *= p ** e
    return a

def h(f):
    return sum(math.log(p) * (1 - p ** -e) / (p - 1) for p, e in f.items())

def model(f, S, rng):
    la = sum(e * math.log(p) for p, e in f.items())
    plist = sorted(f); logs = {p: math.log(p) for p in plist}; tot = 0
    for _ in range(S):
        A = dict(f); lnmu = la + math.log(rng.random()); n = 0; first = True
        while True:
            if not first: lnmu -= -math.log(rng.random())
            first = False; n += 1
            for p in plist:
                if A[p] and rng.random() < 1 / p:
                    v = 1
                    while v < A[p] and rng.random() < 1 / p: v += 1
                    lnmu -= v * logs[p]; A[p] -= v
            if lnmu <= 1e-9: break
        tot += n
    return tot / S

def truth(a, S, rng):
    return sum(L(a, rng.randrange(1, a)) for _ in range(S)) / S

def isprime(n):
    if n < 2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % p == 0: return n == p
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for b in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(b, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def row(label, f, S, rng, with_truth=True):
    a = value(f); la = math.log(a); H = h(f)
    t = truth(a, S, rng) if with_truth else float('nan')
    m = model(f, max(S, 2000), rng)
    print(f"{label:>22} | ln a {la:9.1f} | mean {t:8.2f} | model {m:8.2f} | mean/ln a {t/la:6.3f} | "
          f"ln a/(1+h) {la/(1+H):8.2f} | mean/(ln a/lnln a) {t/(la/math.log(la)):5.2f}", flush=True)

def lcm_f(y, K):
    f = {}
    for p in primes(y):
        e, t = 0, p
        while t <= y: e += 1; t *= p
        f[p] = e * K
    return f

if __name__ == "__main__":
    fam = sys.argv[1]; S = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    rng = random.Random(20261016)
    if fam == "lcm":
        for y, K in [(5, 40), (10, 3), (10, 10), (10, 30), (20, 6), (20, 20), (30, 15), (50, 10), (100, 5)]:
            row(f"lcm(1..{y})^{K}", lcm_f(y, K), S, rng)
    elif fam == "hcn":
        for a in [5040, 55440, 720720, 735134400, 963761198400, 97821761637600, 74801040398884800]:
            row(f"HCN {a}", factor(a), S, rng)
    elif fam == "pow2":
        for k in (60, 200, 600):
            row(f"2^{k}", {2: k}, S, rng)
    elif fam == "tuned":
        for y in (10, 30, 100, 300, 1000):
            f = {p: max(1, round(y / (p - 1))) for p in primes(y)}
            row(f"tuned y={y}", f, S if y <= 100 else (800 if y == 300 else 200), rng)
    elif fam == "primes":
        for e in (20, 50, 100, 200):
            p = rng.randrange(10 ** e, 2 * 10 ** e) | 1
            while not isprime(p): p += 2
            row(f"prime ~1e{e}", {p: 1}, S, rng)
    elif fam == "shcn_model":
        for eps in (0.3, 0.2, 0.15, 0.1, 0.08):
            y = int(2 ** (1 / eps)) + 2
            f = {p: int(1 / (p ** eps - 1)) for p in primes(y) if int(1 / (p ** eps - 1)) >= 1}
            la = sum(e * math.log(p) for p, e in f.items())
            m = model(f, 3000 if len(f) < 200 else 400, rng)
            print(f"superior-HCN eps={eps} | primes {len(f)} | ln a {la:9.1f} | model {m:8.2f} | model/ln a {m/la:.3f}", flush=True)
