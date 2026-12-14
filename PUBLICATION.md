# Mean length of finite Pierce expansions at a fixed denominator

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

The earlier [long draft](paper/mean-lower-bound.pdf) treats additional results
on highly divisible denominators. The [notebook](paper/research.pdf) records
work on powers of two and several approaches to upper bounds. Neither document
is required for the proof in the main manuscript.

The [October review](OCTOBER-REVIEW.md) and [root Lean project](OCTOBER.md)
concern the earlier work. The verification project for this paper lives in
[`verification/`](verification/README.md).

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
   Section 6 using Proposition 4.1 and Lemma 5.1 as black boxes. The key point is that
   the two laws compared at the end of a pair of intervals retain the
   numerator. Appending further steps contracts the absolute error.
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
   For the other conductors
   the equal last digits remain after Section 3. Read (4.10)–(4.15) to
   check that the sum over possible removed factors is made only once
   per entire common ending. The Lean theorem `ordered_tail` verifies
   this iteration given the one-step estimate. The project proves the
   estimate for the ordered operators in `PierceIterate`. The final
   cutoff can depend on the output divisor.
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
The [Lean project](verification/README.md) proves Theorems 1.1 and 1.2
from the integer recursion. See [the statements](verification/PierceStatements.lean)
and [the final results](verification/PierceTheorems.lean). The two
local estimates used by the rational grid argument are both discharged.
Lean also proves the [normal limit](verification/PierceNormal.lean),
[simultaneous coupling](verification/PierceSimultaneous.lean),
[tail consequences](verification/PierceTailScales.lean) and
[obstruction to comparing full words](verification/PierceWordEscape.lean).
The real cylinder formula follows from the
[floor algorithm and Lebesgue measure](verification/PierceRealLaw.lean).
Independent review remains necessary.

## Author decisions before circulation

- The byline follows the [October manuscript](paper/pierce-length-mean.pdf).
  Confirm authorship, contact details and any acknowledgements or funding
  before release. No affiliation was assumed.
- The final section discloses substantive use of OpenAI Codex in the
  mathematics, exposition and verification. Review the statement and any
  venue-specific requirements before submission.
- The natural subject is number theory, with Pierce expansions, iterated
  remainders and rational grids as keywords. The repository retains its
  [Apache 2.0 license](LICENSE). Confirm the venue, preprint license and
  distribution of the optional supplement.
