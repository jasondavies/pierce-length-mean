# Mean length of finite Pierce expansions at a fixed denominator

## Universal lower bound

For a fixed positive integer $N$, choose $m$ uniformly from $1$ through
$N$. Apply $m \leftarrow N \bmod m$ until zero. Write $Q(N)$ for the
mean number of divisions, including the last.

The [review draft](paper/uniform-mean.pdf) gives a uniform lower bound
for all sufficiently large integers $N$.

$$
Q(N) \ge \frac{\log N}{100\log\log N}.
$$

For $1 \le j \le (\log N)/(100\log\log N)$ the fraction of starts
of length at most $j$ is $O(\exp(-c(\log N)/j))$ for an absolute
constant $c>0$. Both bounds hold for coprime numerators as well.

Theorem 1.2 compares two statistics with the model in which each
positive integer $a$ is selected independently with probability $1/(a+1)$.
These statistics are the counts of digits in geometric intervals below
$X$ and the gcd of their product with $N$. The comparison holds jointly
with the starting gcd, and also on the grid of reduced fractions, for
$\log X\le (\log N)/(96\log\log N)$.

See the [publication notes](PUBLICATION.md) for the proof outline,
literature, reproducible source archive and scope of verification.
[Lean](verification/README.md) verifies both main theorems from the integer
recurrence. See the [statements](verification/PierceStatements.lean) and
[proofs](verification/PierceTheorems.lean). The supplement also proves
the [normal limit](verification/PierceNormal.lean),
[simultaneous count comparison](verification/PierceSimultaneous.lean)
and [obstruction to comparing full words](verification/PierceWordEscape.lean).
[Exact grid tests](code/test_uniform_mean.py),
[phase tests](code/test_uniform_phases.py),
[initial digit tests](code/test_uniform_initial.py), and
[weighted sieve and subgrid tests](code/test_uniform_weights.py)
complement the paper.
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
