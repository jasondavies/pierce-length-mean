# Averages over denominators

Let $P(n)$ be the maximum length over starting numerators at denominator $n$.
The [draft](drafts/average-length.pdf) bounds the average of $P(n)$ over
$n\le X$. Since $Q(n)\le P(n)$, all these upper bounds also apply to the mean.

| Bound | Method |
| --- | --- |
| $O(X^{1/6})$ | Count pairs of small drops by congruences and longer runs by spacing reduced fractions. |
| $O_\varepsilon(X^{1/7+\varepsilon})$ | Apply Poisson summation to three drops, then use the same estimate to control short vectors in the lattice for a fourth drop. |

The second estimate holds for every $\varepsilon>0$, even when averaging
over primes or any set of $X^{1-o(1)}$ integers up to $X$. This includes
the multiples of $E=X^{o(1)}$. The question of logarithmic order for
$Q(p)$ at primes remains open.

[Proof](drafts/sections/average.tex) · [Checks](../code/test_average.py) · [Data](../data/average.json)

## Short intervals and prescribed factors

Both estimates below concern averages over subsets of $[X,2X)$.

- **Intervals of length $X^\kappa$.** For $0<\kappa\le1$ the upper bound is
  $X^{1/4-\delta}\exp(O((\log\log X)^2))$, where
  $\delta=\min(1/36,((\sqrt{1+8\kappa}-1)/4)^2)$.
  A saving over the quarter power also holds if the logarithm of the
  interval length grows faster than $\sqrt{\log X}\log\log X$.
  This includes intervals of length $\exp(y)$ starting at $n_y$.
- **Multiples of $E$.** For fixed $0<\eta\le1/10$ and
  $E\le X^{3/4-\eta}$ the bound is $O_\eta(X^{1/4-10^{-15}\eta^6})$.
  This allows large prescribed factors such as $E=n_y$.
  The proof uses [Heath-Brown's derivative estimate](https://arxiv.org/abs/1601.04493).

These averages leave open the upper bound at [the individual denominator $n_y$](highly-divisible.md).
The finite checks cover both types of shared remainders, the congruence
lattice and the passage to primitive pairs.

[Proof](drafts/sections/sparse.tex) · [Checks](../code/test_sparse_grids.py) · [Data](../data/sparse_grids.json)
