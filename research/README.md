# Research on Pierce expansions

The [main paper](../paper/uniform-mean.pdf) proves a uniform lower bound
of order $\log N/\log\log N$ for the mean length $Q(N)$. The notes here
cover open questions, earlier proofs and numerical experiments. The
[Lean guide](../verification/README.md) describes exactly which results
in the main paper are formalised.

## Open questions

| Question | Where to start |
| --- | --- |
| Is the uniform lower bound sharp in order along some sequence? | [Highly divisible denominators](highly-divisible.md) covers the candidate family, the missing upper bound and the significance of a sublogarithmic mean. |
| Is the mean of order $\log p$ for primes? | The [estimates for averages](averages.md) bound the maximum length averaged over primes, short intervals and multiples. |
| Is $Q(2^k)$ asymptotic to $k\log 2/(1+\log 2)$? | The [notes on powers of two](dyadic/) separate what is known about initial digits from the open estimates for complete trajectories. |

See [earlier lower bounds](lower-bounds.md) for the progression from reverse
counts to overlapping intervals and a separate bound for very short expansions.

## Drafts and evidence

| Document | Scope |
| --- | --- |
| [Extended draft](drafts/mean-lower-bound.pdf) · [source](drafts/mean-lower-bound.tex) | Sections 1–6 give an earlier proof of the uniform bound. [Sections 7–18](drafts/mean-lower-bound.pdf#page=19) develop the highly divisible family and related estimates. |
| [Average maximum length](drafts/average-length.pdf) · [source](drafts/average-length.tex) | A short, self-contained account of the estimates averaged over denominators. |
| [Research notebook](drafts/research.pdf) · [source](drafts/research.tex) | Full arguments, including dyadic estimates and counterexamples. Sections 16–27 and 28–29 also appear in the two shorter drafts above. |
| [October archive](october/) | The earlier square-root bound, the transition for the full digit record, and the documentation for the root Lean project. |

The [reproduction guide](reproduction.md) covers the shared LaTeX sources,
[code](../code/) and [data](../data/). These drafts were developed with
OpenAI Codex and await independent mathematical review.
