# Powers of two

For $N=2^k$ let $Q_k=Q(N)$ include the last division. The goal is to prove
or refute

$$
Q_k \sim \alpha k,\qquad \alpha=\frac{\log 2}{1+\log 2}.
$$

The [universal lower bound](../../paper/uniform-mean.pdf) implies
$Q_k\gg k/\log k$. Both directions of $Q_k\asymp k$ remain open.
The [earlier dyadic proofs](../lower-bounds.md) explain where the
overlapping intervals method came from.

## Three ways into the problem

For a nonterminal remainder $m$, let $\mu=m/2^{v_2(m)}$ be its odd part.
Band $d$ consists of the states with $2^{k-d}\le\mu<2^{k-d+1}$.
Write $T_{k,d}$ for the expected number of visits to that band. Then

$$
Q_k=1+\sum_{d=1}^{k-1}T_{k,d}.
$$

| Approach | What remains to prove |
| --- | --- |
| [Initial bands](initial-bands.md) | Control the uncapped mean beyond square-root distance and extend the comparison to distances proportional to $k$. |
| [Upper bounds](upper-bounds.md) | Bound drift, the mean number of visits per exponent level, or the change in mean under doubling. The notes distinguish sufficient conditions from stronger claims ruled out by counterexamples. |
| [Visit probabilities](visits.md) | Prove that the signed discrepancy between actual visits and the residue average is $o(k)$. Pointwise bounds fail on exceptional states. |

For the definitions and reductions see [Section 8 of the notebook](../drafts/research.pdf#page=49).
If $M_k$ is the mean on odd numerators, then $2Q_k=Q_{k-1}+M_k$
and $Q_0=1$. Thus the predicted asymptotic is equivalent to $M_k\sim\alpha k$.

## Numerical evidence

The [sampled residuals](../../data/mean_residuals.csv) place $Q_k-\alpha k$
near $-0.75$ at exponents 512, 1024 and 2048. These data cannot
distinguish a bounded correction from a very slowly growing one.
See [reproduction](../reproduction.md) for the sampling and enumeration commands.
