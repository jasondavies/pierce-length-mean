# A uniform lower bound for the mean length of finite Pierce expansions

Paper and code for the following result.

For 1 ≤ b ≤ a, let L(b, a) be the length of the Pierce expansion of b/a, and let
Q(a) = (1/a) Σ_{b≤a} L(b, a).

**Theorem.** For every c < √2 and every sufficiently large a,
#{b ≤ a : L(b, a) ≤ c√(ln a)} ≤ a·exp(−η_c √(ln a)). Hence Q(a) ≥ (√2 − o(1))√(ln a) uniformly
in a, for both the full average and the average over b coprime to a. This improves the bound
Q(a) = Ω(log log a) of Erdős–Shallit (1991).

The paper also proves:
- an asymptotic formula for how often a given digit r ≤ exp(0.4√ln a) occurs;
- an exact gcd identity for the expansion.

It also states a random model, supported numerically, that predicts Q(a) ≍ ln a/ln ln a along
an explicit family of highly divisible a.

## Contents

| Path | What |
|---|---|
| `paper/pierce-mean.tex`, `.pdf` | the paper |
| `code/pierce_mean.py` | sampled mean of L(b, a) and the random model (Table 1); seed fixed |
| `code/fixed_a_inequality_check.py` | exact check of the counting inequality (Lemma 7) using cylinder lengths |
| `code/fixed_denominator.c` | exhaustive run over all b < a: length histogram, lower-tail counts, digit occupancy (Proposition 10) |
| `data/` | outputs of the above |

## Reproducing

```sh
cd paper && pdflatex pierce-mean.tex && pdflatex pierce-mean.tex
cd code
python3 pierce_mean.py primes      # also: pow2, lcm, hcn, tuned, shcn_model  -> data/<family>.txt
python3 fixed_a_inequality_check.py   # -> data/fixed_a_inequality_check.txt
gcc -O2 -o fixed_denominator fixed_denominator.c -lm && ./fixed_denominator 1000003
```

`tuned` takes a long time; the y = 1000 case dominates. `data/fixed_a_1e6.txt` collects
`fixed_denominator` runs for a = 1000003, 2^20, 720720, 997920, 1081080 and 999983.

## License

Apache-2.0 (see `LICENSE`).
