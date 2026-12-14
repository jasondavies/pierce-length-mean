# A $\log N/\log\log N$ lower bound for the mean length of finite Pierce expansions

[Manuscript](paper/uniform-mean.pdf) · [Complete LaTeX source](paper/uniform-mean.tex) · [Proof checks](verification/README.md)

This is the focused manuscript for author and independent mathematical review.
It is self-contained apart from standard background and cited prior results.
All files and builds are local. No submission, upload or external communication
is part of the build.

## Scope and positioning

Take the uniform mean over integers from 1 through N, including the division
that first produces zero. Write L = log N and S = log L.

- Theorem 1.1 gives Q(N) ≥ L/(100 S) for every sufficiently large N and for the
  mean over coprime starts. On either grid the fraction of starts of length
  at most j is O(exp(-cL/j)) uniformly from 1 to L/(100 S), for an absolute
  c > 0.
  The proof gives no numerical threshold for N.
  In particular the fraction below c_B L/S is O_B(L^(-B)) for any fixed
  B > 0 with a sufficiently small c_B > 0.
- Theorem 1.2 compares the joint law of the vector of digit counts in cells
  [D^i,D^(i+1)) truncated at X and the gcd of the product of **all** digits
  below X with N. The sum of absolute differences is O(exp(-c₀ L/log X))
  through log X ≤ L/(96 S) for a sufficiently large absolute integer D. The
  same bound holds for the probability of termination below the cutoff.
  The theorem retains the starting gcd as an independent variable in
  the comparison law and gives the same estimate on coprime starts.
  There is a normal limit for the total count at growing cutoffs.
- The theorem concerns a compressed record. At the upper end of this range
  the full independent word law gives negligible probability to any set
  of N words. A full-word approximation there is impossible.
- The leading constant in the minimum order remains undetermined. In
  particular, the proof leaves open the uniform logarithmic lower bound,
  Q(n_y) = o(log n_y), logarithmic order for primes and the proposed
  asymptotic for powers of two. A comparison in total variation allows
  an exceptional set to dominate an unbounded mean.

The [research notes](research/) index the other drafts and open questions.
The root Lean project belongs to the [October archive](research/october/).
The verification project for this paper lives in [`verification/`](verification/README.md).

## Prior results

- [Erdős and Shallit (1991), Theorem 7 and p. 44](https://www.numdam.org/item/JTNB_1991__3_1_43_0/)
  give a lower bound of order log log N and suggest a logarithmic one.
- [Ahn (2026), Theorems 1.1 and 1.2](https://arxiv.org/pdf/2610.26594#page=3)
  gives a square-root lower bound with an explicit error and exponential
  decay in √L at length a√L for fixed 0 < a < √2. Theorem 1.1 here gives
  exponential decay in √L at every fixed multiple, with an implicit rate.
- [Kešelj (1996), Theorem 3](https://cs.uwaterloo.ca/research/tr/1996/21/cs-96-21.pdf#page=21)
  and [Chase and Pandey, Theorem 1.2](https://arxiv.org/pdf/2211.08374#page=3)
  give lower bounds at scale L/S for the maximum at each denominator.
  The present paper needs a bound for a large proportion of starting values.
- [Shallit (1986), Theorems 14 and 15](https://www.mathstat.dal.ca/FQ/Scanned/24-1/shallit.pdf)
  gives the independent selection law for real inputs. Section 2.1 derives
  the finite version directly.

The literature comparison is preliminary. A search cannot certify priority.

## Guide for a mathematical reader

1. Start with the deduction of Theorem 1.1 from Theorem 1.2. Then read
   Section 6 using Proposition 4.1 and Lemma 5.1 as black boxes. Each
   local comparison retains the numerator and denominator. Continuing
   both weighted measures to the same final cutoff cannot increase
   the sum of absolute differences.
2. Check (2.2)–(2.9) with arbitrary common factors allowed in the input.
   Only the gcd supplied by the digits has been divided out. In particular,
   the denominator after a word can exceed the denominator in lowest terms.
3. For the main analytic step, read Lemma 3.1 for small gcds and
   Lemmas 3.2–3.4 for different last digits with large gcds. The projections
   act on units. In Lemma 3.1 the trace bound is applied on each coset
   after compression to the exceptional characters. The diagonal bound
   follows by extending the sum of squares to all residues and using
   additive Parseval. In Lemma 3.2 the
   factor at a prime dividing the multiplier can have
   modulus one at the prime 2. The lift estimate allows this.
4. Section 4.1 controls small Fourier conductors. Check (4.5) after
   writing a = hgk. The absolute errors are summed on the units before
   the block norm is taken. The scalar in (4.6) may depend on the two
   conductors. It is bounded by one and independent of the bin.
   In Section 4.2, [`Window.fee`](verification/PierceGap.lean) assigns
   the three error terms to each output divisor independently of the cutoff.
   [`Window.one_step`](verification/PierceSharpRecurrence.lean) gives
   (4.12)–(4.13). Check in [`Window.whole_ending`](verification/PierceWholeEnding.lean)
   that (4.15) sums over removed factors just once per common ending,
   even when the cutoff depends on the output divisor.
   [`Window.sharp_restart`](verification/PierceSharpPowers.lean) splits
   the proof of (4.4) at four steps.
5. Lemma 5.1 controls the initial density by ranking possible predecessors
   at fixed gcds. The progression for a digit constrains the next auxiliary
   divisor. Check how the threshold in the backward induction absorbs
   the cost of the first term of this progression. The full lemma is
   proved in `initial_norm` in `PierceEarly.lean`.
6. In Section 6 the scale of the first pair differs from the later pairs.
   The first uses a common budget for the smallest digits and exceptions
   on the intermediate scales. The later pairs need the
   polynomial prefactor of (4.4). The junction then advances one cell
   at a time. Each comparison removes its own
   temporary restrictions before the continuation is appended. Hence
   the right endpoints can decrease after the first comparison. The
   open grids have mass at most one.
   In (6.7) the sum over records of the absolute coefficient masses is
   at most two. This prevents a loss from the number of output records.
7. Section 6.5 explains why knowing the gcd at the reduced denominator
   would be insufficient for the joint law. The extra prime exponents
   are recovered with a cost at most τ(b²) on the subgrid of index b.
   Möbius inversion then gives the starting gcd using the original
   denominator in the digit record.

## Numerical margins in the proof

- The moment for G uses θ = 1/(6S). By (6.1) the harmonic excess
  at θ is at most the unweighted harmonic sum. The exponent 1/96
  is less than 0.09/6 − 1/1000, giving the loss bound (6.2). A subgrid
  with log denominator ≥ 0.99L retains log denominator ≥ 0.90L under
  that cut.
- The refinement after (4.8) has a local majorant tending to one at
  primes. Two more steps raise the value at large primes to three.
  Squaring and summing costs at most T^(9+o(1)). Each use of (4.15)
  costs T^(1/2+o(1)) in norm. The stated bounds allow exponents
  5.06 for a uniform input and 5.59 in (4.4).
- For x ≤ L/(96 S) the final width W is at least 32 S. The loss
  0.75 log(4/3) − 0.0001 − 5.59/32 exceeds 0.033 in (6.5), and
  0.033 × 32 exceeds 1. This absorbs O(L) comparisons.
- After the first comparison, at most 1.30(W + log D) digits give
  a log product bounded by 1.30(1/3 + 1/1000 + o(1))L. In the sampling error, 0.44 is
  strictly below half of 0.90. The upper range in Theorem 1.2
  then leaves room to prove the lower tail up to L/(99 S) and
  the mean bound with denominator 100.

## Reproduction

From the repository root, run the following command with Python 3.10 or
later and a TeX installation including Latin Modern, microtype, mathtools,
amsmath, amsthm, amssymb, geometry, xcolor and hyperref.

```sh
python3 -B scripts/publication.py
```

The script runs three passes of pdfLaTeX with shell escape disabled in a
fresh temporary directory. It rejects warnings and overfull or underfull
boxes, tests an isolated copy of the Python supplement, regenerates the
exact data, and writes the following files to `build/uniform-mean/`.

| File | Contents |
| --- | --- |
| `uniform-mean.pdf` | PDF compiled from the single source |
| `uniform-mean-source.tar.gz` | Only `uniform-mean.tex`, including the bibliography |
| `uniform-mean-supplement.tar.gz` | Lean project, verification guide, four Python test files, calculation script and exact data |
| `SHA256SUMS` | SHA-256 digests of the three files above |

The source can also be built by running `pdflatex uniform-mean.tex` three
times. To include the Lean build and axiom audit, first set up the
[pinned Lean dependencies](verification/README.md), then run

```sh
python3 -B scripts/publication.py --lean --verify-pdf
(cd build/uniform-mean && sha256sum -c SHA256SUMS)
```

For a clean build with kernel replay, run `python3 -B verify.py --replay`
from `verification/`. The audit checks each public theorem in the project.
The optional `--verify-pdf` checks byte equality to the tracked PDF. This
requires the same TeX environment. The scripts pin the PDF date and archive
metadata. A TeX distribution or font change can change the PDF bytes.

### Reproduction record for the 14 December draft

The standalone supplement builds with Lean 4.35.0 and the pinned Mathlib
revision. A fresh compile from the archive and a Lake build in the checkout
produced identical proof exports. All six kernels in the
[export check](verification/README.md#checking-the-dependencies-as-well)
accepted the terms. The export contains all 1,880 public theorem statements
from 229 local proof modules and their dependencies. Its only axioms are
`propext`, `Classical.choice` and `Quot.sound`.

The following SHA-256 digests identify the files checked on Linux.
The proof export is regenerated locally with `verify.py --replay --export`
as described in the guide. It is 533,601,237 bytes and is omitted from the
archives.

| File | SHA-256 |
| --- | --- |
| PDF | `b40e1f6eaa5c8c09a6317ace48d62fe964fd0f4d945c78ffbe1022bc50cf6fff` |
| LaTeX source archive | `d4674432f54f4eea797f5f623f8e5c8a2b272889f63b4ce55179f36bfd140ef2` |
| Supplement archive | `bfb85088e2b0ee8baf923d7ae11106ee71134bab0644c1dbc99593520aed375b` |
| Proof export | `3aecdaca4229abf200dd4363b594b9edeb1fcf933106300a3cb08092cf39d29c` |

## Reviewing the formal statements

Start with [`PierceResults.lean`](verification/PierceResults.lean).
Theorem 1.1 is `mean_and_tail`. It counts the final division in the
[integer recursion](verification/PierceWords.lean). Theorem 1.2 is
`comparison_explicit`. Its [two distances](verification/PierceAtomLaws.lean)
sum absolute differences of atom probabilities, with no factor of 1/2.
The [model](verification/PierceObservable.lean) uses independent
Bernoulli choices. Both results hold without unproved hypotheses.

The [list of declarations in manuscript order](verification/README.md#results-in-manuscript-order)
also covers all six numbered lemmas, Proposition 4.1, the normal limit,
the simultaneous coupling, the obstruction for complete words and the
weighted subgrid comparison. The [equation index](verification/README.md#index-of-numbered-equations)
links intermediate estimates to their Lean sources. The guide includes an optional
[proof export and kernel check](verification/README.md#checking-the-dependencies-as-well)
that covers the terms used from the libraries. A human review should
compare these statements and their definitions with the paper and assess
the argument, exposition and claims of novelty.

### Checking the original definitions

The optional [comparison with the October project](scripts/CompareOctober.lean)
identifies the lengths for every pair of natural numbers. On the rational
grid it also identifies the full digit lists, the last digit and the
record used in Theorem 1.2. It proves the lower bounds for both original
means and the tail bound using the original length function.

The two projects pin the same Lean and Mathlib versions. Once their
dependencies are available, run the following from the repository root
on Linux or macOS.

```sh
lake build PierceLengthMean.Chain
(
  cd verification
  lake build
  LEAN_PATH="$(lake env printenv LEAN_PATH):$PWD/../.lake/build/lib/lean" \
    lean -DautoImplicit=false -DwarningAsError=true ../scripts/CompareOctober.lean
)
```

The comparison imports only the original remainder chain and the current
proofs. The standalone supplement has no dependency on the October project.

## Hexagon preparation

Use [the standalone source](paper/uniform-mean.tex) as the single
pdfLaTeX entry point. The [Hexagon source requirements](https://hexagonmath.org/about)
exclude Lean code. Page 25 directs readers to the companion repository.
Before deposit, check that the [verification guide](https://github.com/jasondavies/pierce-length-mean/tree/main/verification)
and [main declarations](https://github.com/jasondavies/pierce-length-mean/blob/main/verification/PierceResults.lean)
open without signing in. The root Lean project covers the October paper.

## Author decisions before circulation

- The byline follows the [October manuscript](research/october/pierce-length-mean.pdf).
  Confirm authorship, contact details and any acknowledgements or funding
  before release. No affiliation was assumed.
- The final section discloses substantive use of OpenAI Codex in the
  mathematics, exposition and verification. Review the statement and any
  venue-specific requirements before submission.
- The natural subject is number theory, with Pierce expansions, iterated
  remainders and rational grids as keywords. The repository retains its
  [Apache 2.0 license](LICENSE). Confirm the venue, preprint license and
  distribution of the optional supplement.
