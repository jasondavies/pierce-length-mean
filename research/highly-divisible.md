# Highly divisible denominators

For integers $y\to\infty$ put

$$
N=n_y=\prod_{p\le y}p^{\max(1,\operatorname{round}(y/(p-1)))},
\qquad L=\log N,\quad S=\log L,\quad u=\log S.
$$

Round ties to even. Since $L\sim y\log y$, proving $Q(n_y)=O(y)$
would match the order of the [universal lower bound](../paper/uniform-mean.pdf).
Even $Q(n_y)=o(L)$ would rule out a uniform logarithmic lower bound.
Both upper bounds remain open.

## Which steps need an upper bound?

Over a complete trajectory, let $D_1$ count the steps that change the
reduced denominator and $Z$ the steps that leave it unchanged.
The [decomposition](drafts/sections/gains.tex) gives

$$
Q(n_y)=\mathbb E D_1+\mathbb E Z,\qquad \mathbb E D_1\asymp y.
$$

Thus the matching upper bound is equivalent to **$\mathbb E Z=O(y)$**.
For a modified family with extra copies of the larger primes,
$\mathbb E D_1=y+O(y/\log\log y)$ and the same question about $Z$ remains.

On the original grid, restrict to digits below
$X=\lfloor\exp(y(1-K/u))\rfloor$ for a sufficiently large fixed $K$.
In probability the restricted count $Z(X)$ is asymptotic to
$e^{-\gamma}y/\log y$ and its longest consecutive run to $\log y/\log\log y$.
Here $\gamma$ is Euler's constant. This leaves the contribution of rare
long runs and of steps beyond the cutoff uncontrolled.

The [data](../data/gain_counts.json) include every start through $y=7$
and samples through $y=4000$. The [collector](../code/gain_counts.py)
accepts `--fast` for python-flint arithmetic.

## Long trajectories

[Section 18 of the extended draft](drafts/mean-lower-bound.pdf#page=70)
gives two [estimates](drafts/sections/descent.tex) towards the sublogarithmic target.

**Tail of the logarithm.** The expected logarithms of the last digit
and the full length $\ell$ are $O(L/u)$. On either the full or coprime
grid, for $K/u\le b<1$,

$$
\Pr(\log\ell>bL/4+C S^2)
\ll \exp\left(-c\min\left\{\sqrt{Lu},\frac{b S u}{1-b}\right\}\right).
$$

This still allows exceptional starts to dominate the arithmetic mean.

**Long paths within a level.** On the full grid let $w(x)$ be the fraction
of starts visiting remainder $x$ and put $z(x)=x/\gcd(x,N)$. For
$0<\eta\le\log 2$, assign $x$ the level $\lfloor\log(z(x)/w(x))/\eta\rfloor$.
Edges within a level form disjoint paths. The gcd stays fixed along
each path, and both the remainder and $w$ vary by a factor below $e^\eta$.

The expected number of levels visited is $O(L/(\eta u))$.
Take $\eta=u^{-1/4}$ and count at most $\lfloor\sqrt u\rfloor$ visits
per level. The resulting mean is $O(L/u^{1/4})$. For $Q(n_y)=o(L)$ it
is necessary and sufficient that the sum over longer components of
their size times the visit probability at their largest remainder be $o(L)$.

[Checks](../code/test_descent.py) compare visit sets with inverse trees.
The [data](../data/descent.json) include all starts at $n_7$ and at
720719, 720720 and 720721.

## Lower bound, model and samples

Choosing [blocks by count](drafts/sections/tuned.tex) gives
$Q(n_y)\ge(1-o(1))y$. The comparison reaches $\log X=y(1-K_B/u)$.
The [factorization formula](drafts/sections/factorization.tex) estimates
the expected log gcd through that cutoff by a sum of truncated Poisson means.

The independent arithmetic model from the [October paper](october/pierce-length-mean.pdf)
has expected stopping time $y-(1-C_*+o(1))y/\log y$, where
$0.765541<C_*<0.765611$ by [integer bounds](../code/tuned.py).
Transferring that prediction to the grid remains open.

For $y=2000$ and $4000$ the [sampled means](../data/tuned_samples.json)
divided by $L/S$ were 1.2852 and 1.2777 respectively.
[Section 8](drafts/mean-lower-bound.pdf#page=23) gives sample sizes and
standard errors. The [sampler](../code/tuned_samples.py) uses integer
division and supports `--fast` with python-flint.

## Information retained by the comparison

The [grouped history theorem](drafts/sections/records.tex) keeps the
remaining numerator and the product of factors removed in each group
of $k$ successive selected digits after an initial cutoff. Divide out only
the factors supplied by the digits. Let $W$ count the starts sharing the
record of a uniform start. If $t=\log X\asymp y$ and $(1-t/y)u\to\infty$,
then for fixed $k$,

$$
\frac{\log W}{tu}\ \longrightarrow\ \max(\log k-1,0)
\quad\text{in probability}.
$$

Resampling the numerator near the final cutoff approximates the joint
record in total variation for groups of three and fails for pairs.
The theorem allows group sizes to vary by prime.
The [checks](../code/test_records.py) include [exact enumeration](../data/records.json).

The [uncapped estimates](drafts/sections/uncapped.tex) cover a shorter
range, $\log X\le c\sqrt{Lu}$. The expected count of digits below $X$
is $H_X-1+O(X^{-2})$ with $H_X$ the harmonic number. For
$\log X\ge S^{62}$ in this range, $\mathbb E Z(X)\sim e^{-\gamma}\log X/\log y$.
The [checks](../code/uncapped.py) and [data](../data/uncapped.json)
cover the reverse count and adaptive intervals.

## Upper bounds from product cutoffs

For a complete trajectory, stop when the digit product crosses a
threshold and bound the continuation using the remaining denominator.
Put $W=\sqrt{Lu}$ in this section. The successive bounds for both
the full and coprime means have the common form

$$
\log Q(N)\le \frac L4-2\sqrt a\, W+
\sqrt a\,(1-\gamma+\log\zeta(5/4)+o(1))\frac W u.
$$

| Method | $a$ | Denominators | Evidence |
| --- | --- | --- | --- |
| [One product cutoff](drafts/sections/remaining.tex) | $1$ | $n_y$ | [Checks](../code/remaining.py) · [Data](../data/remaining.json) |
| [Two cutoffs and spacing](drafts/sections/spacing.tex) | $3/2$ | $n_y$ | [Checks](../code/spacing.py) · [Data](../data/spacing.json) |
| [Reciprocal phases](drafts/sections/reciprocals.tex) | $29/19$ | $n_y$ | [Checks](../code/reciprocals.py) · [Data](../data/reciprocals.json) |
| [Two differences](drafts/sections/dual.tex) | $81/53$ | $n_y$ | [Checks](../code/test_dual.py) · [Data](../data/dual.json) |
| [Averaging over multiples](drafts/sections/multiples.tex) | $2$ | A set of size $x^{1-o(1)}$ up to $x$ | [Checks](../code/multiples.py) · [Data](../data/multiples.json) |

The first bound uses [Davies's quarter-power estimate](https://github.com/jasondavies/pierce-quarter-power).
The two correction terms are sharp for the negative moment at that
cutoff. The log probability of removing no factor is
$-2W+(1-\gamma+o(1))W/u$.

The spacing comparison applies to any denominator. It keeps the count,
crossing digit and gcd of a prefix whose product crosses about $\sqrt N$,
and the entire continuation up to a second product of about $N$. The
Weil bound for Kloosterman sums and a count of equal affine phases extend
the first threshold to $N^{10/19-o(1)}$. Two differences in the Fourier
variable and [Fouvry, Kowalski and Michel, Corollary 3.3](https://arxiv.org/pdf/1405.2293#page=18)
extend it to $N^{28/53-o(1)}$.

The final row uses a variable cofactor to count close frequencies by
inverting both words at an auxiliary denominator. The strongest saving
here for $n_y$ itself is the row with $a=81/53$. All these estimates
retain the leading term $L/4$.
