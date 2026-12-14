# Visit probabilities and residue averages

For [powers of two](README.md), put $N=2^k$ and fix an odd part
$3\le\mu<N$. With $q=\lfloor N/\mu\rfloor$, the number of starts
visiting $\mu$ is $\Omega_q(\mu N^{-1})$. The inverse is taken modulo
an odd period. Let $W_q$ be the average of $\Omega_q$ over that period.
[Proposition 42](../drafts/research.pdf#page=229) gives the exact split

$$
Q_k=B_k+E_k,\qquad B_k=1+\frac1N\sum_{\substack{3\le\mu<N\\\mu\ {\rm odd}}}
W_{\lfloor N/\mu\rfloor}.
$$

The [residue averages](../../data/visit_average.csv) satisfy
$W_q\sim cq$ with $c=2/(1+\log 2)$ by a Mellin transform and the
Wiener–Ikehara theorem. In fact $B_k=\alpha k+\beta+o(1)$ for an
explicit constant $\beta$. This makes the conjecture equivalent to
$E_k=o(k)$, a bound on the **signed** discrepancy. The calculations
include residue averages through $q=2^{20}$ and independent exact
checks on small examples.

## Congruence biases

A three-state matrix product gives limiting weights per quotient
$3c/4,9c/8,9c/8$ for residues $0,1,2$ modulo three respectively.
The bias persists on the actual grid. In the first $D=\lfloor a\sqrt k\rfloor$
bands, with $0<a<c_*=0.9665940609\ldots$, multiples of three contribute
$\alpha D/4+\kappa_3+o(1)$ visits on average. Their share of the baseline
is $\alpha D/3+O(1)$. The two classes of states, divisible by three and
coprime to three, have discrepancies of opposite sign and magnitude
$\alpha D/12+O(1)$. Their sum is exponentially small in $\sqrt k$.

Taking absolute values **inside** the sum for $E_k$ gives a discrepancy
$D_k$ with

$$
\liminf_{k\to\infty}\frac{D_k}{\sqrt k}\ge\frac{\alpha c_*}{6}
=0.0659513395\ldots.
$$

Exact marked counts through $k=27$, digit-subset enumeration and forward
trajectories check the identities. Cancellation in the remaining bands
is open.

### How much does conditioning change the baseline?

For odd $m$ let $V_q^{(m)}(r)$ be the average of $\Omega_q$ conditional on
residue $r$ modulo $m$. Substituting $V_q^{(m)}(\mu N^{-1})$ for $W_q$
in $B_k$ gives $B_k^{(m)}$. The contribution to the difference from
$\mu\ge A$ is at most $(m-1)C_W/A$ in absolute value for odd $A\ge3$,
where $C_W=\sup_q W_q/q\le2$. Coupling the nested digit sums gives
$W_q\le2q-1$. Taking $A=3$ shows that any $m=o(k)$ preserves the leading
coefficient $\alpha$.

For each fixed odd $m$, including prime powers, the
[residue profiles](../drafts/sections/residue-limit.tex) give

$$
\frac{V_q^{(m)}(r)}{q}\longrightarrow cH_m(r),\qquad
B_k^{(m)}-B_k\longrightarrow
\delta_m=c\sum_{\substack{\mu\ge3\\\mu\ {\rm odd}}}
\frac{H_m(\mu)-1}{\mu}.
$$

Here $H_m$ averages over multiplication-by-two orbits. In particular
$\delta_3=(c/8)((\log 3)/2-1)=-0.06654676286\ldots$.
Under refinement by divisibility the profiles form a nonconstant
martingale. The convergent Romanoff sum over odd $d$ of
$1/(d\,\operatorname{ord}_d(2))$ bounds their second moments, so
they converge in $L^2$ to a profile $H$ on the odd profinite integers.
Exact checks cover affine transitions, ancestor counts, orbit moments
and conditioning under prime-power refinement.

## Full residue weights and exceptional orbits

For uniform odd-prime residues the [full weights](../drafts/sections/residue-l1.tex)
satisfy $\|\Omega_q/q-cH\|_{1+\eta}\ll(\log q)^{-\epsilon}$ for some
$\epsilon,\eta>0$. The proof removes paths with too many primes dividing
an intermediate residue minus one, then uses the spread of valuations to
control the remaining second moment. [Finite checks](../../code/test_residue_l1.py)
compare shifted kernels and complete periods. The [examples](../../data/residue_l1.json)
through $q=11$ scale the orbit profile to each period's exact mean.

Two obstructions limit what one can infer from this convergence.

- **Exceptional orbits.** $H_m(1)$ increases weakly under divisibility
  and diverges along every cofinal sequence. For the product of primes
  $p\le X$ congruent to $3$ or $5$ modulo eight it is $\gg\log X$.
  This holds at every integral power of two, including inverse powers.
  For the odd lcm through 43, $H_m(1)=11.90904\ldots$ while the second
  moment is $1.086013\ldots$. Yet $\Omega_{2^k}(2^{-k})=2^{k+1}-1$,
  so the normalised weight tends to two. The two orders of limits
  disagree at the terminal odd part $1$, which is excluded from $E_k$.
- **Divergent second moment.** For all sufficiently large $q$,
  $\mathbb E_r[(\Omega_q(r)/q)^2]\gg\sqrt{\log q}$.
  The [proof](../drafts/sections/visit-second-moment.tex) uses a central
  valuation window, marked Fourier coefficients for growing odd moduli
  and positive Ramanujan correlations. Complete ancestor periods, exact
  visit counts and character sums check the terms independently.
  The [spectral data](../../data/visit_spectral.csv) measure reference
  energies. The [samples](../../code/visit_moments.py) through $q=8192$
  use uniform residues. Neither calculation measures the second moment
  along actual dyadic trajectories.

## Actual dyadic grids

The [individual visit theorem](../drafts/sections/grid-profile.tex) applies
on both grids as $d\to\infty$ with $d\log(2+d)\le a\log N$ for a small
absolute $a>0$. Let $P_k(\mu)$ be the probability of visiting odd part
$\mu$. For $\mu$ uniform in band $d$, $\mu P_k(\mu)$ converges in
distribution to $cH$. Keeping only the last $h$ visits in the band,
where $h$ is a small multiple of $\min(d,(\log N)/d)$, gives a summed
absolute error $O(d^{-\epsilon})$ against the explicit orbit profile.

The full band mean equals $\alpha$ plus the expected number of visits
to an explicit exceptional set, up to the same error. The set contains
at most an $O(\exp(-b h\log h))$ fraction of odd states. A trajectory
hits it with probability $O(\exp(-b h))$ for some $b>0$. **How many
visits occur given a hit?** This is the missing estimate.
[Exact checks](../../code/test_grid_profile.py) compare trajectories on both
grids with recursive ancestor counts.

The [merger theorem](../drafts/sections/merger-extremes.tex) studies the
positive remainder $m$ after processing digits below $R=2^d$ in the
same range. For a random start on either grid let $p(m)$ denote the
probability of that endpoint, $j=v_2(m)$ and $T=\log R$. Then
$\log(2^k p(m)/(2R\,2^j))$ has leading term $(2\log 2-3/2)\log T$
in probability and a Gumbel limit after finer centring and scaling.
The proof uses the largest adjusted count of primes dividing one minus
a recent normalised remainder. [Finite checks](../../code/test_merger_extremes.py)
verify the formulas. The [data](../../data/merger_extremes.json) separate
exact grids from an independent Poisson model whose convergence is
slow even with deterministic penalties. Rare large multiplicities
remain uncontrolled.

## Pointwise obstructions

The discounted ancestor polynomial $F_q(r;1/2)$ has residue average
$q$ but reaches at least $(2/3)q\log_2 q-O(q)$ on realisable residues.
The ratio of discounted visits to entries approaches four along one
sequence and equals $45/11$ at $(K,\mu)=(9,77)$. A [prime-interval
construction](../drafts/research.pdf#page=223) gives
maximum ratio $\gg q/(\log q)^3$ along $q=2^h$. At quotient 128 and
exponent 606 the ratio reaches $150.3852198\ldots$. Checks include
complete unit-residue averages and 40,584 ancestors in a smaller example.
The [summed entry comparison](upper-bounds.md#entries-into-a-level)
remains open.

A [large-prime construction](../drafts/sections/prime-amplification.tex)
gives stronger bounds for the individual weights,

$$
\max_r F_q(r;1/2)\ge(1/4+o(1))\frac{q^2}{\log q},\qquad
\max_r\Omega_q(r)\ge(\sqrt\pi/4+o(1))\frac{q^{3/2}}{\log q}.
$$

These residues occur at nonterminal states. Along an unbounded sequence
of exponents $\max_\mu\mu P_k(\mu)\gg\sqrt k/(\log k)^{3/2}$, ruling out
a harmonic envelope with any fixed power of $\log k$ as coefficient.
Small periods and literal inverse trees verify certificates through
$q=256$. Exceptional states can carry very little total probability,
so these bounds leave the mean open.

## Stopping and terminal quotients

Stopping when the odd part first falls below an integer $A\ge3$ discards
at most $\lfloor A/2\rfloor-1$ nonterminal steps and a total quotient
valuation of at most $\lfloor\log_2(A-1)\rfloor$. Any $A_k=o(k)$ preserves
the target asymptotic. The stopped conditional baseline has leading term
$\alpha k$ for odd $m_k=o(kA_k)$, allowing $m_k=o(k^{3/2})$ when
$A_k\asymp\sqrt k$.

If the [mean drift](upper-bounds.md#valuation-drift) before stopping,
divided by $k$, has nonpositive limsup, then $\limsup Q_k/k\le1$.
Paired samples at exponents 64, 256 and 1024 with cutoffs from 1 to 4096
leave the drift and its second moment open.

Let $J_H$ be the base-two logarithm of the final quotient on the
odd grid at exponent $H$. The [terminal bounds](../drafts/sections/terminal-window.tex)
give $w_H\le J_H\le H-w_H$ outside an exceptional set of probability
$O_B(H^{-B})$, where $w_H=b_B H/\log(2+H)$. For large $h$ and some
absolute $c_1,c_2>0$ they also give

$$
h+c_1\frac{h}{\log h}\le G_h=2+\sum_{H\ge1}\Pr(J_H\le h)\le c_2h\log h.
$$

This improves the earlier quadratic bound $\limsup G_h/h^2\le(\log 2)/2$.
The earlier argument also gives exponential decay in $\sqrt H$ for
$\Pr(J_H\le\lfloor c\sqrt H\rfloor)$ when $0<c<\sqrt{2/\log 2}$.
The [inverse masses](../../data/terminal_mass.csv) through $h=9$ and the
[forward distributions](../../data/terminal_distribution.csv) through $H=27$
check the finite identities.
