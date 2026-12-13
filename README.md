# Pierce lengths for general denominators and powers of two

## Universal lower bound

For a fixed positive integer `N`, start from uniform `1 <= m <= N`
and count divisions in `m <- N mod m` through the division producing
zero. Write `Q(N)` for the mean. The [main paper](paper/uniform-mean.pdf)
([single LaTeX source](paper/uniform-mean.tex)) gives the following
bound for every sufficiently large integer `N`.

    Q(N) >= log(N) / (100 log log(N)).

More precisely, for 1 <= j <= log(N) / (100 log log(N)) the fraction
of starts of length at most j is O(exp(-c log(N)/j)) for an absolute
constant c > 0. This gives the same mean bound over
coprime numerators. Theorem 1.2 compares the **joint record** of
counts of digits in geometric intervals and the gcd of their total
product with `N` to the independent selection law. This reaches
`log X <= log N / (96 log log N)` with an absolute choice of the
ratio of successive interval endpoints. The proof compares two
consecutive intervals at a time. It retains the last numerator, so the
next comparison can start with the same deterministic continuation.

See the [publication notes](PUBLICATION.md) for the proof outline,
literature, reproducible source archive and scope of verification.
[Lean](verification/README.md) checks finite arithmetic statements.
[Exact grid tests](code/test_uniform_mean.py),
[phase tests](code/test_uniform_phases.py) and
[initial digit tests](code/test_uniform_initial.py) complement the paper.
The analytic proof has yet to receive independent review.

## Guide to the repository

| Where to start | Contents |
| --- | --- |
| [Paper](paper/uniform-mean.pdf) · [source](paper/uniform-mean.tex) | The current manuscript for independent review |
| [Review guide](PUBLICATION.md) · [supplement](verification/README.md) | Proof outline, references, checks and reproducible archives |
| [Research notes](RESEARCH.md) | Further results and open questions on powers of two, primes, highly divisible denominators and averages over denominators |
| [October project](OCTOBER.md) · [October review](OCTOBER-REVIEW.md) | The earlier manuscript, digit-law transition, numerical model and formal proofs |

The current paper supersedes the square-root mean bound in the
[October manuscript](paper/pierce-length-mean.pdf). The October
[digit-law paper](paper/digit-law-transition.pdf) studies the entire set
of small digits. The new argument retains counts and arithmetic information
and reaches a larger cutoff.

The written proof leaves open a matching upper bound. In particular,
whether `Q(n_y) = o(log n_y)` for the proposed highly divisible denominators
remains unresolved. See the [upper bound discussion](RESEARCH.md#the-sublogarithmic-upper-bound-question).

## Reproduce the review draft

Run `python3 -B scripts/publication.py` from the repository root to build
the PDF, test the supplement and create source and supplement archives in
`build/uniform-mean/`. For the current paper the Lean project is in
[`verification/`](verification/README.md). The root Lean project,
`formalization.yaml`, `Challenge.lean` and `Solution.lean` concern the
earlier results only.

This repository combines the development histories of `pierce-length-mean`
and `power-of-two`. Both projects' manuscripts, code and data are available
in this checkout. See [LICENSE](LICENSE) for the repository license.
