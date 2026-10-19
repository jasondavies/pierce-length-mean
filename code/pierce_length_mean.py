"""Mean Pierce length L(a,b) over b (fixed denominator a): sampled truth vs the arithmetic Pierce model.

L(a,b) = number of positive terms of m_1 = b, m_{i+1} = a mod m_i (Erdos-Shallit's P(b,a)).

Model (Section 6 of the paper): mu = m/gcd(m,a), A = a/gcd(m,a). Start from ln mu = ln a + ln U
(modelling m_1 = b). Each step: from the second step on, ln mu drops by an Exp(1) variable (the
Pierce shrink); at every step it also drops by v_p*ln p for each p | A, where v_p is the p-adic
valuation of a "random" digit (P(v_p >= j) = p^-j), capped by the remaining exponent of p in A
(depletion). At step 1 these gains model gcd(b, a). L = number of steps until ln mu <= 0 (mu = 1),
with a 1e-9 tolerance for rounding.

Usage: python3 pierce_length_mean.py FAMILY [samples]
  FAMILY in: lcm, hcn, tuned, primes, pow2, shcn_model
  An explicit sample count applies to every row. Comparison models use at least 2000
  samples; shcn_model uses exactly the requested count. Omitting samples keeps
  the published defaults: 3000, except tuned y=300/1000 use 800/200 truth samples
  and the largest shcn_model row uses 400 model samples.
"""
import argparse, json, random, math
from pathlib import Path

def L(a, b):
    """Return L(b, a) in the paper's notation: the Pierce length of b/a (denominator first here)."""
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

def verify_prime_certificate(cert):
    """Verify a recursive Pocklington certificate using exact integer arithmetic.

    Leaves are proved by trial division. Otherwise a certified prime q divides
    n-1, q*q > n, w**(n-1) = 1 mod n, and gcd(w**((n-1)/q)-1, n) = 1.
    Every prime divisor of n must then be 1 mod q and exceed sqrt(n).
    See Brillhart, Lehmer and Selfridge (1975), Theorem 4 and Corollary 1:
    https://doi.org/10.1090/S0025-5718-1975-0384673-1.
    """
    if not isinstance(cert, dict): return False
    n = cert.get('n')
    if type(n) is not int or n < 2: return False
    if 'factor' not in cert:
        return n <= 1_000_000 and all(n % p for p in range(2, math.isqrt(n) + 1))
    child = cert['factor']
    if not isinstance(child, dict): return False
    q, w = child.get('n'), cert.get('witness')
    if type(q) is not int or not 2 <= q < n or q * q <= n: return False
    if type(w) is not int or not 1 < w < n or (n - 1) % q: return False
    return (verify_prime_certificate(child) and pow(w, n - 1, n) == 1 and
            math.gcd(pow(w, (n - 1) // q, n) - 1, n) == 1)

def prime_family():
    """Load and certify the fixed denominators used by the prime experiment."""
    path = Path(__file__).resolve().parent.parent / 'data' / 'prime_certificates.json'
    entries = json.loads(path.read_text())
    if [entry['exponent'] for entry in entries] != [20, 50, 100, 200]:
        raise ValueError('Unexpected prime-family exponents')
    result = []
    for entry in entries:
        e, cert = entry['exponent'], entry['certificate']
        if not verify_prime_certificate(cert) or not 10 ** e <= cert['n'] < 2 * 10 ** e:
            raise ValueError(f'Invalid prime certificate for exponent {e}')
        result.append((e, cert['n']))
    return result

def row(label, f, S, rng):
    a = value(f); la = math.log(a); H = h(f)
    t = truth(a, S, rng)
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

def positive_samples(value):
    try:
        samples = int(value)
    except ValueError:
        raise argparse.ArgumentTypeError('samples must be a positive integer') from None
    if samples <= 0:
        raise argparse.ArgumentTypeError('samples must be a positive integer')
    return samples

def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('family', choices=('lcm', 'hcn', 'tuned', 'primes', 'pow2', 'shcn_model'))
    parser.add_argument('samples', nargs='?', type=positive_samples,
                        help='sample count for every row (omit for published defaults)')
    args = parser.parse_args(argv)
    fam, S = args.family, args.samples if args.samples is not None else 3000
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
            samples = S if args.samples is not None or y <= 100 else (800 if y == 300 else 200)
            row(f"tuned y={y}", f, samples, rng)
    elif fam == "primes":
        for e, p in prime_family():
            row(f"prime ~1e{e}", {p: 1}, S, rng)
    elif fam == "shcn_model":
        for eps in (0.3, 0.2, 0.15, 0.1, 0.08):
            y = int(2 ** (1 / eps)) + 2
            f = {p: int(1 / (p ** eps - 1)) for p in primes(y) if int(1 / (p ** eps - 1)) >= 1}
            la = sum(e * math.log(p) for p, e in f.items())
            samples = S if args.samples is not None else (3000 if len(f) < 200 else 400)
            m = model(f, samples, rng)
            print(f"superior-HCN eps={eps} | primes {len(f)} | ln a {la:9.1f} | model {m:8.2f} | model/ln a {m/la:.3f}", flush=True)

if __name__ == "__main__":
    main()
