# Mean length of finite Pierce expansions at a fixed denominator

[Manuscript](paper/uniform-mean.pdf) · [Complete LaTeX source](paper/uniform-mean.tex) · [Proof checks](verification/README.md)

This is the focused manuscript for author and independent mathematical review.
It is self-contained apart from standard background and cited prior results.
All files and builds are local. No submission, upload or external communication
is part of the build.

## Scope and positioning

Take the uniform mean over integers from 1 through N, including the division
that first produces zero. Write L = log N and S = log L.

- Theorem 1.1 gives Q(N) ≫ L/S for every sufficiently large N and for the
  mean over coprime starts. The fraction of all starts of length at most j
  is O(exp(-cL/j)) uniformly from 1 to b L/S, for absolute b, c > 0.
  In particular the fraction below c_B L/S is O_B(L^(-B)) for any fixed
  B > 0 with a sufficiently small c_B > 0.
- Theorem 1.2 compares the joint law of the vector of digit counts in cells
  [D^i,D^(i+1)) truncated at X and the gcd of the product of **all** digits
  below X with N. The sum of absolute differences is O(exp(-c₀ L/log X))
  through log X ≤ b₀ L/S for a sufficiently large absolute integer D. The
  same bound holds for the probability of termination below the cutoff.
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

## Prior results

- [Erdős and Shallit (1991), Theorem 7 and p. 44](https://www.numdam.org/item/JTNB_1991__3_1_43_0/)
  give a lower bound of order log log N and suggest a logarithmic one.
- [Ahn (2026), Theorems 1.1 and 1.2](https://arxiv.org/pdf/2610.26594#page=3)
  gives a square-root lower bound with an explicit error and exponential
  decay in √L at length a√L for fixed 0 < a < √2. Theorem 1.1 here gives
  exponential decay in √L at every fixed multiple, with an implicit rate.
- [Kešelj (1996)](https://cs.uwaterloo.ca/research/tr/1996/21/cs-96-21.pdf)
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
   act on units. The factor at a prime dividing the multiplier can have
   modulus one at the prime 2. The lift estimate allows this.
4. Section 4.1 controls small Fourier conductors. For the other conductors
   the equal last digits remain after Section 3. Read (4.10)–(4.15) to
   check that the sum over possible removed factors is made only once
   per entire common ending. The Lean theorem `ordered_tail` verifies
   this iteration conditionally on the one-step estimate. The final
   cutoff can depend on the output divisor.
5. Lemma 5.1 controls the initial density by counting inverse choices with
   fixed gcds. Check how the progression for the preceding digit allows
   the auxiliary divisors to be summed in reverse order, and how the
   pairwise coprime factors can be tested at the initial numerator.
6. In Section 6 the scale of the first pair differs from the later pairs.
   The first admits a subexponential prefactor. The later pairs need the
   polynomial prefactor of (4.4). The order of choice is the absolute cell
   ratio D, the width constant K and finally the cutoff constant b₀.
   Count and denominator restrictions discard mass without renormalizing.
   Equation (6.7) compares signed sums, so small residue norm survives
   the transfer to a short final grid.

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
| `uniform-mean-supplement.tar.gz` | Lean project, verification guide, three Python test files, calculation script and exact data |
| `SHA256SUMS` | SHA-256 digests of the three files above |

The source can also be built by running `pdflatex uniform-mean.tex` three
times. To include the Lean build and axiom audit, first set up the
[pinned Lean dependencies](verification/README.md), then run

```sh
python3 -B scripts/publication.py --lean --verify-pdf
(cd build/uniform-mean && sha256sum -c SHA256SUMS)
```

The optional `--verify-pdf` checks byte equality to the tracked PDF. This
requires the same TeX environment. The scripts pin the PDF date and archive
metadata. A TeX distribution or font change can change the PDF bytes.
The Lean verification covers the specific finite statements listed in the
supplement. The analytic estimates and the two main theorems have written
proofs and still need independent review.

## Author decisions before circulation

- The byline follows the earlier manuscript in the associated
  `pierce-length-mean` project. Confirm authorship, contact details and
  any acknowledgements or funding before release. No affiliation was assumed.
- The final section discloses substantive use of OpenAI Codex in the
  mathematics, exposition and verification. Review the statement and any
  venue-specific requirements before submission.
- The natural subject is number theory, with Pierce expansions, iterated
  remainders and rational grids as keywords. Confirm the target venue,
  licensing and how to distribute the optional supplement.
