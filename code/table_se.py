"""Standard errors for Table 1 of the paper.

Replays exactly the random draws of `pierce_length_mean.py` (same seed, same order of rows within each
family), so the means below coincide with those in data/<family>.txt; the script checks this.
For each Table 1 row it prints the sampled mean of L(b, a) and the model mean, each with its
standard error (sample standard deviation / sqrt(number of samples)).

Usage: python3 table_se.py > ../data/table_se.txt   (the tuned family takes the longest)
"""
import math, random
from pathlib import Path
import pierce_length_mean as pm

DATA = Path(__file__).resolve().parent.parent / 'data'

def model_samples(f, S, rng):
    """`pierce_length_mean.model`, returning the individual step counts (identical rng calls)."""
    la = sum(e * math.log(p) for p, e in f.items())
    plist = sorted(f); logs = {p: math.log(p) for p in plist}; out = []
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
        out.append(n)
    return out

def mean_se(xs):
    n = len(xs); m = sum(xs) / n
    var = sum((x - m) ** 2 for x in xs) / (n - 1)
    return m, math.sqrt(var / n)

def family_rows(fam, S=3000):
    if fam == 'primes':
        return [(f"prime ~1e{e}", {p: 1}, S) for e, p in pm.prime_family()]
    if fam == 'pow2':
        return [(f"2^{k}", {2: k}, S) for k in (60, 200, 600)]
    if fam == 'lcm':
        return [(f"lcm(1..{y})^{K}", pm.lcm_f(y, K), S) for y, K in
                [(5, 40), (10, 3), (10, 10), (10, 30), (20, 6), (20, 20), (30, 15), (50, 10), (100, 5)]]
    if fam == 'hcn':
        return [(f"HCN {a}", pm.factor(a), S) for a in
                [5040, 55440, 720720, 735134400, 963761198400, 97821761637600, 74801040398884800]]
    if fam == 'tuned':
        return [(f"tuned y={y}", {p: max(1, round(y / (p - 1))) for p in pm.primes(y)},
                 S if y <= 100 else (800 if y == 300 else 200)) for y in (10, 30, 100, 300, 1000)]

TABLE = {'primes': ['prime ~1e20', 'prime ~1e200'], 'pow2': ['2^600'],
         'lcm': ['lcm(1..20)^20', 'lcm(1..50)^10'],
         'hcn': ['HCN 963761198400', 'HCN 74801040398884800'],
         'tuned': ['tuned y=100', 'tuned y=300', 'tuned y=1000']}

def stored_means(fam):
    out = {}
    for line in (DATA / f'{fam}.txt').read_text().splitlines():
        parts = [s.strip() for s in line.split('|')]
        out[parts[0]] = (float(parts[2].split()[1]), float(parts[3].split()[1]))
    return out

def main():
    for fam, wanted in TABLE.items():
        rng = random.Random(20261016); stored = stored_means(fam)
        rows = family_rows(fam); last = max(i for i, r in enumerate(rows) if r[0] in wanted)
        for label, f, S in rows[:last + 1]:
            a = pm.value(f)
            t = [pm.L(a, rng.randrange(1, a)) for _ in range(S)]
            m = model_samples(f, max(S, 2000), rng)
            (tm, tse), (mm, mse) = mean_se(t), mean_se(m)
            if (round(tm, 2), round(mm, 2)) != stored[label]:
                raise AssertionError((label, tm, mm, stored[label]))
            if label in wanted:
                print(f"{label:>22} | mean {tm:8.2f} ± {tse:5.2f} | model {mm:8.2f} ± {mse:5.2f} | "
                      f"model - mean {mm - tm:+6.2f} ± {math.hypot(tse, mse):5.2f}", flush=True)

if __name__ == '__main__':
    main()
