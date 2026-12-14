# A $\log N/\log\log N$ lower bound for the mean length of finite Pierce expansions

[Hexagon 2612.02005](https://hexagonmath.org/2612.02005) · [PDF](paper/uniform-mean.pdf) · [LaTeX source](paper/uniform-mean.tex) · [Review guide](PUBLICATION.md) · [Lean proofs](verification/README.md)

Choose $m$ uniformly from $1,\ldots,N$ and iterate $m \leftarrow N \bmod m$
until zero. The number of divisions is the length of the Pierce expansion
of $m/N$. Write $Q(N)$ for its mean.

**Theorem 1.1.** For every sufficiently large integer $N$,

$$
Q(N) \ge \frac{\log N}{100\log\log N}.
$$

For $1\le j\le (\log N)/(100\log\log N)$, the probability of at most
$j$ divisions is $O(\exp(-c(\log N)/j))$ for an absolute $c>0$.
Both bounds also hold when $m$ is chosen uniformly among numerators
coprime to $N$.

**Theorem 1.2** compares the digits below $X$ with a model that selects
each integer $a\ge1$ independently with probability $1/(a+1)$. For
$\log X\le (\log N)/(96\log\log N)$, the comparison controls the joint
distribution of the digit counts in geometric intervals and the gcd of
the digit product with $N$.

A matching upper bound remains open. See the [research notes](research/)
for this and related questions.

## Verification

The [Lean formalisation](verification/PierceResults.lean) proves both
theorems from the integer recurrence.
The written proof awaits independent review.

From the repository root, run `python3 -B scripts/publication.py` to build
the PDF, run the numerical tests and create the source and supplement
archives in `build/uniform-mean/`. To include the Lean build and axiom
audit, [set up the Lean dependencies](verification/README.md#building-and-inspecting-the-results)
and add `--lean`.
