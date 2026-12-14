> **October 2026 archive.** The [current paper](../../paper/uniform-mean.pdf) supersedes the mean bound below. The Lean proofs described here apply to the October work.

# A uniform lower bound for the mean length of finite Pierce expansions

[Paper](pierce-length-mean.pdf) · [Source](pierce-length-mean.tex) · [Lean blueprint](BLUEPRINT.md) · [Review record](REVIEW.md)

For 1 ≤ b ≤ a, let L(b, a) be the length of the Pierce expansion of b/a, and let
Q(a) = (1/a) Σ_{b≤a} L(b, a).

**Theorem.** For every c < √2 and every sufficiently large a,
#{b ≤ a : L(b, a) ≤ c√(ln a)} ≤ a·exp(−η_c √(ln a)). Hence Q(a) ≥ (√2 − o(1))√(ln a) uniformly
in a, for both the full average and the average over b coprime to a. This improves the bound
Q(a) = Ω(log log a) of [Erdős–Shallit (1991)](https://doi.org/10.5802/jtnb.41).

Ahn’s [October 19 preprint](https://arxiv.org/abs/2610.26594) obtains the same leading
mean bound and exponential lower tail, with an explicit mean error and a more general
discrepancy theorem. The occupancy estimate and formal verification here are separate
contributions.

The paper also proves:
- an asymptotic formula for how often a given digit r ≤ exp(0.6√ln a) occurs;
- an exact gcd identity for the expansion.

It also states a random model, supported numerically, that suggests Q(a) ≍ ln a/ln ln a along
an explicit family of highly divisible a, if the model is accurate there. The model does not
apply to every denominator: it fails for primes p ≡ ±1 modulo a highly divisible number of
comparable size (Table 2). The model and its conjecture are not formalized.

## Joint distribution of small digits

[A sharp transition in the joint law of small Pierce digits](digit-law-transition.pdf)
gives a conventional proof of a stronger distribution result: for a uniformly chosen
numerator, the entire set of digits ≤ exp(c√ln a) approaches the independent Bernoulli
law in total variation when c < √2, while its distance tends to one when c > √2.
The critical window has a Gaussian profile. The draft also gives a central limit theorem
for the number of digits below the cutoff; this is not a limit theorem for full length.

`PierceLengthMean/Information.lean` verifies the general finite probability bounds used
in the draft. The application to Pierce pattern intervals and the Gaussian limit are
not yet formalized. The draft needs independent review and a further novelty assessment.
Run `python3 code/digit_law.py` for exact checks, or
`python3 code/digit_law.py --table 1000 10000 100000` to reproduce `data/digit_law.csv`.
Build the research PDF with three `pdflatex` passes from `research/october/`, setting
`SOURCE_DATE_EPOCH=1792627200 FORCE_SOURCE_DATE=1` (October 22, 2026).

## Contents

Paths and commands are relative to the repository root.

| Path | What |
|---|---|
| [Digit law source](digit-law-transition.tex) | Joint digit-law research draft and proofs |
| `code/digit_law.py`, `data/digit_law.csv` | exact pattern checks and exhaustive distribution comparisons |
| `code/pierce_length_mean.py` | sampled mean of L(b, a) and the random model (Table 1); seed fixed |
| `code/fixed_a_inequality_check.py` | exact check of the counting inequality (Lemma 7) using cylinder lengths, over 1 ≤ b < a |
| `code/fixed_denominator.c` | exhaustive run over all b < a: length histogram, lower-tail counts, digit occupancy (Proposition 10) |
| `code/table_se.py` | standard errors for Table 1, replaying the exact draws of `pierce_length_mean.py` (→ `data/table_se.txt`) |
| `code/model_failures.py` | denominators where the random model fails, Table 2 (→ `data/model_failures.txt`) |
| `data/` | outputs of the scripts above |
| `data/prime_certificates.json` | exact prime denominators and recursive Pocklington certificates |
| `code/test_numerics.py` | regression checks for the numerical tools |
| `PierceLengthMean/` | Lean proofs of the October manuscript's results and the finite information lemmas |
| `Challenge.lean`, `Solution.lean`, `comparator.json` | independent statements and their Palomar proof comparison |
| `Axioms.lean` | axiom audit of the thirteen submitted results |
| `formalization.yaml` | sources, authorship, automation, review, and scope metadata |
| `scripts/check-math.py` | independent exact checks of expansions, gcd identities, and counting bounds |
| `scripts/check-lean-sources.py` | checks that every Lean source uses the module system |
| `scripts/cache-mathlib.py` | fetches prebuilt dependencies for the root Lean project |
| `scripts/verify-comparator.sh` | local Comparator run of Challenge against Solution (adapted from PalomarTemplate) |
| `.github/workflows/ci.yml` | CI: metadata, Lean build and comparison, numerics, exact checks, and paper build |

## Reproducing

Run from the repository root:

```sh
(cd research/october && export SOURCE_DATE_EPOCH=1792368000 FORCE_SOURCE_DATE=1 &&
  for pass in 1 2 3; do pdflatex pierce-length-mean.tex || exit; done)
cd code
python3 pierce_length_mean.py primes > ../data/primes.txt  # also: pow2, lcm, hcn, tuned, shcn_model
python3 fixed_a_inequality_check.py > ../data/fixed_a_inequality_check.txt
gcc -O2 -o fixed_denominator fixed_denominator.c -lm && ./fixed_denominator 1000003
```

The first command rewrites `research/october/pierce-length-mean.pdf`.
Three passes resolve the PDF outline. The archived PDFs retain their
original file identifiers, which can change when building in a different
directory. CI compares the extracted text.
`shcn_model` is the slowest family; every family finishes in well under a minute on a current
machine. The sampling scripts draw numerators
uniformly from 1 ≤ b < a, and `fixed_denominator` enumerates 1 ≤ b < a. The paper's counts use
1 ≤ b ≤ a; the difference is the single numerator b = a, which has L = 1. `data/fixed_a_1e6.txt` collects
`fixed_denominator` runs for a = 1000003, 2^20, 720720, 997920, 1081080 and 999983.
Histograms print every populated bin below 200 and an explicit `>=200` overflow count when needed.

The `primes` family uses the fixed denominators in `data/prime_certificates.json`. Before sampling,
the script verifies every certificate by exact integer arithmetic: small primes by trial division,
then larger primes by Pocklington's criterion using a certified factor of `n - 1` exceeding `√n`.
These denominators are the same for every sample count. Each is an arbitrary fixed prime
n in [10^e, 2·10^e), of the form n = kq + 1 with a smaller certified prime q > √n, so that its
certificate is a short Pocklington chain. Their exact values play no other role; the script that
generated them is not included. Invalid families and nonpositive sample
counts are rejected, and the inequality checker exits unsuccessfully if any check fails.

Run the regression checks from the repository root (Python 3 and GCC required):

```sh
python3 -m unittest discover -s code -p 'test_*.py'
python3 scripts/check-math.py
```

## Lean formalization

`PierceLengthMean/` contains complete Lean 4 proofs, with no `sorry`, of:
- Theorem 1 (`lower_tail`);
- Corollary 2 (`mean_lower`, `mean_lower_coprime`);
- Proposition 10 (`occupancy`, and `occupancy_wide_explicit` with C = 6 for a ≥ e⁴⁰⁹⁶);
- the retained smaller-range bound (`occupancy_explicit`, r ≤ exp(0.4√ln a), C = 2 + 4e³
  for a ≥ e¹³);
- Lemma 11 (`gcd_step`, `cc_dvd_mod`, `stop_iff`, `budget`);
- the fact that `len a b` is the standard Pierce length (`pierce_expansion`, `digit_strictMonoOn`,
  `last_digit_gap`).

All the main theorems depend only on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`.

`Challenge.lean` independently restates thirteen results using only Mathlib. Its thirteen
deliberate proof holes are confined to that statement module; `Solution.lean` imports
the completed proofs without importing Challenge. All source modules use Lean's module
system. `lake build` also builds Challenge, Solution, and the axiom audit.

The build uses Lean v4.35.0 and Mathlib v4.35.0. Run these commands from the
repository root with Python 3.10 or later.

```sh
python3 scripts/cache-mathlib.py
lake build
bash scripts/verify-comparator.sh  # Linux and bubblewrap required
```

Comparator checks the independent statements and their proofs with Lean, NanoDa, and
con-ron. Use an ordinary checkout with project-local dependencies for this check: a
`.lake/packages` symlink to another workspace is not visible inside its sandbox.
GitHub Actions runs the build, comparison, metadata checks, numerical regressions,
exact mathematical checks, and paper build. These local checks do not replace Palomar's
verification and editorial review at the final public commit.

The formal proofs avoid measure theory. Section 7 of the paper explains how they differ from the
written proofs.

## License

Apache-2.0 (see `LICENSE`).
