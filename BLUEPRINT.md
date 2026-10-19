# Lean blueprint

This blueprint describes the Lean formalization in `PierceLengthMean/` of the proved results in
`paper/pierce-length-mean.tex`. The formalization uses no measure theory. Lengths of real cylinders
are replaced by explicit weights on digit strings. The moment bound (Lemma 8) is proved by a
potential-function induction over first-crossing strings, not by coupling.

Conventions:
- Indices are 0-based.
- `rem a b i = m_i`, with `m_0 = b` and `m_{i+1} = a % m_i`.
- `digit a b i = a / m_i`.
- `len a b = L(b,a)`.
- `pre a b k` is the list of the first `k` digits.
- `cQ q i`, `cP q i` are the convergents:
  `Q_0 = 1`, `Q_{i+1} = q_i Q_i`, `P_0 = 0`, `P_{i+1} = q_i P_i + (-1)^i`.

## Chain.lean (paper Lemma 4)

- **`len` facts.**
  - `len a b` is the first index `i` with `m_i = 0`. Prove by strong induction on `b`, using
    `len a (m+1) = len a (a % (m+1)) + 1`, so `rem a b (i+1) = rem a (a % b) i`.
  - For `i < len`, `m_i > 0`; also `m_{len} = 0`.
  - `m` strictly decreases while it is positive, hence `rem_le_of_le_len`.
- **`rem_succ_mul_le`.** Write `a = q m + m'` with `m' < m`. Then `m'(q+1) = m'q + m' ≤ qm + m' = a`.
- **`digit_lt_digit`.** We have `m' = m_{i+1} > 0`. Then `(q+1) m' ≤ a` gives `a / m' ≥ q + 1`.
- **`digit_pos`.** `m_i ≤ b ≤ a` and `m_i > 0`.
- **`digit_le`.** `m_i ≥ 1`.
- **`conv_identity`.** By induction on `i`:
  `a P_{i+1} - b Q_{i+1} = q_i (a P_i - b Q_i) + (-1)^i a = (-1)^i (a - q_i m_i) = (-1)^{i+2} m_{i+1}`.
  This uses `a = q_i m_i + a % m_i`, which also holds when `m_i = 0` in Lean.
- **`eq_of_pre_len_eq`.**
  - The lengths agree, so the digits agree for `i < L` (via `pre_getD`).
  - Hence `cQ` and `cP` agree at `L`.
  - The identity with `m_L = 0` gives `a P = b Q = b' Q`.
  - `Q ≠ 0` because all digits are `≥ 1`.

## Window.lean

### `window_card_le`

Let `k = p.length`, and let `b` lie in the set.
- By `conv_identity` at `k`: `b Q = a P + (-1)^k m_k` (in ℤ), where `Q = p.prod` and
  `P = cP (fun i => p.getD i 0) k`. Use `cQ_congr`/`cP_congr` to replace `digit a b` by `p`.
- The window condition gives:
  - `T < a / m_k`, so `(T+1) m_k ≤ a`;
  - `a / m_k ≤ U`, so `a < (U+1) m_k`;
  - and `m_k > 0`.
- So `m_k ∈ (a/(U+1), a/(T+1)]`.
- Hence `b Q` lies in a real interval of length `ℓ = a(1/(T+1) - 1/(U+1))` whose position
  depends only on `(a, p)` (the sign is `(-1)^k`).
- Distinct `b` give values of `b Q` that differ by at least `Q`.
- So the count is at most `ℓ/Q + 1`. For example, map `b` into `Icc ⌈u/Q⌉ ⌊(u+ℓ)/Q⌋`.
- If `p.prod = 0`, the set is empty: digits are `≥ 1` for `b ≤ a`.

### `cyl_card_ge` (converse)

Let `p = [q_0, …, q_{k-1}]` be strictly increasing from 0. For an integer `b`, define `μ_i = (-1)^i (b Q_i - a P_i)`, using the
convergents of `p`.

**Algebra.** `μ_{i+1} = a - q_i μ_i`.

**Claim.** If `0 < μ_k` and `μ_k (q_{k-1} + 1) < a`, then for every `i < k`:
- `0 < μ_i`;
- `q_i μ_i < a < (q_i + 1) μ_i`, so `a / μ_i = q_i` and `a % μ_i = μ_{i+1}`.

Prove this by downward induction. Given `0 < μ_{i+1}` and `μ_{i+1}(q_i + 1) < a`:
- `μ_i = (a - μ_{i+1})/q_i`, which gives the strict bounds;
- then `μ_i (q_{i-1} + 1) ≤ μ_i q_i < a`.

**Consequences.**
- By forward induction, `rem a b i = μ_i` and `digit a b i = q_i` for `i ≤ k`.
- So `k ≤ len` and `pre a b k = p`.
- Also `b = μ_0 ∈ [1, a]`.

**Counting.** The integers `b` with `b Q ∈ (aP, aP + a/(q_{k-1}+1))` (or the mirrored interval,
depending on parity) number at least `ℓ/Q - 1`, where `ℓ = a/(last + 1)`.

## Strings.lean

- **`Str` membership.** `[] ∈ Str _ _ _ (n+1)`, and `m :: p ∈ Str X j P (n+1)` iff
  `j < m ≤ ⌊X/P⌋` and `p ∈ Str X m (P m) n`. Use `Finset.mem_biUnion` and `mem_image`.
- **`mem_Str`.** Induction on `p`. For `m :: p'` we have
  `P m ≤ P m (prod p') ≤ X` because `prod p' ≥ 1`: all entries exceed `m ≥ 1`.
- **`card_Str_le` (Rankin, by induction on `n`).**
  - Let `R(j) = ∏_{m ∈ Ioc j N} (1 + f m)`, with `f m = m^{-(1+ε)}` and `N = ⌊X⌋`.
  - Then `card (Str X j P (n+1)) ≤ 1 + Σ_{m ∈ Ioc j ⌊X/P⌋} card (Str X m (P m) n)`.
  - The induction hypothesis gives `card(Str X m (Pm) n) ≤ (X/(Pm))^{1+ε} R(m)`, and
    `(X/(Pm))^{1+ε} = (X/P)^{1+ε} f m`.
  - The children `m` satisfy `m ≤ ⌊X/P⌋ ≤ N`.
  - Telescoping identity: `R(j) = 1 + Σ_{m ∈ Ioc j N} f(m) R(m)`. Prove by induction on
    `N - j`, using `R(m-1) = (1 + f m) R(m)`.
  - Also `1 ≤ (X/P)^{1+ε}`.
- **`card_Str_le_exp`.**
  - `R(0) ≤ exp(Σ_{m=1}^{N} m^{-1-ε})`.
  - `Σ_{m=1}^{N} m^{-1-ε} ≤ 1 + 1/ε`: for `m ≥ 2`, `m^{-1-ε} ≤ ((m-1)^{-ε} - m^{-ε})/ε`.
    This follows from `(1 - 1/m)^{-ε} = exp(-ε log(1 - 1/m)) ≥ 1 + ε/m`, which uses
    `add_one_le_exp` and `log(1-x) ≤ -x`.

## PotentialW.lean (Lemma 8)

### `wt` recursion

`wt X j P (m :: p) = (j+1)/(m(m+1)) * wt X m (P*m) p`. This follows from `getLastD_cons` and
`prod_cons`.

### `sum_wt_le` (induction on `n`, generalizing `j k P`)

Let `T = ⌊X/P⌋` and `s = λ(n+1)`. Then `Σ_{Str (n+1)} = wt [] + Σ_{m ∈ Ioc j T} (j+1)/(m(m+1)) Σ_{Str X m (Pm) n}`.
Use `sum_insert` (`[]` is not a cons), `sum_biUnion` (pairwise disjoint by head) and
`sum_image` (cons is injective). Apply the induction hypothesis with `k+1 ≤ m`.

- **Case `T ≤ j`.**
  - `wt [] = 1` and there are no children.
  - `X/P < j+1`, so `(P/X)^λ (j+1)^λ ≥ 1`. The other factors are `≥ 1`
    (`B ≥ 1`, `(j+1)^{λn} ≥ 1`).
- **Case `T > j`.**
  - `wt [] = (j+1)/(T+1)` and `P(T+1) > X`.
  - Each child gets the factor `(Pm/X)^λ (m+1)^{λn} B(k+1,n)`, and
    `m^λ (m+1)^{λn} ≤ (m+1)^s`.
  - Bound `wt []` by `(j+1)/(T+1) · (P(T+1)/X)^λ (T+2)^{λn} B(k+1,n)`.
  - Key finite inequality, for `j < T` and `0 ≤ s < 1`:
    `Σ_{m=j+1}^{T} (j+1)(m+1)^s/(m(m+1)) + (j+1)(T+2)^s/(T+1) ≤ (j+2)(j+1)^{s-1}/(1-s)`.
    Proof:
    - `(m+1)/m ≤ (j+2)/(j+1)` and `(j+1)/(T+1) ≤ (j+2)/(T+2)`;
    - `n^{s-2} ≤ ((n-1)^{s-1} - n^{s-1})/(1-s)` for `n ≥ 2`, which telescopes;
    - the tail satisfies `(T+2)^{s-1} ≤ (T+1)^{s-1}/(1-s)`.
  - Finally `(j+2)/(j+1) ≤ (k+2)/(k+1)` since `k ≤ j`, which matches the recursion for `B`.

### `B_le`

- `B λ 0 d = (d+1) ∏_{i=1}^d (1 - iλ)^{-1}`. More generally, prove
  `B λ k n ≤ (k+n+1)/(k+1) · exp(Σ_{i=1}^{n} (iλ + (iλ)^2))` when `λn ≤ 1/2`.
- Use `1/(1-x) ≤ exp(x + x^2)` for `0 ≤ x ≤ 1/2`.
- `Σ_{i≤d} iλ = λ d(d+1)/2` and `Σ (iλ)^2 ≤ d(λd)^2`.

## PotentialR.lean (Proposition 10)

- **`wtR` recursion.** The same as for `wt`.
- **Case `j ≥ r`.** Every `wtR` is 0, since `min(…, r) = r`.
- **`E` recursion, for `j ≤ r`.**
  `E t r j = Σ_{m ∈ Ioc j r} (j+1)/(m(m+1)) m^t E t r m + (j+1)/(r+1)`.
  Proof by downward induction, using `E_j = E_{j+1} · ((j+1) + (j+1)^t)/(j+2)` and
  `(j+1)/(m(m+1)) = (j+1)/(j+2) · (j+2)/(m(m+1))`.
- **`sum_wtR_le` (induction on `n`).**
  - The first term `(j+1)(1/(T''+1) - 1/(r+1))` equals `Σ_{m ∈ Ioc (max T j) r} (j+1)/(m(m+1))`,
    where `T'' = min(max T j, r)`.
  - Each such `m` has `Pm > X`, so the summand is at most `(j+1)/(m(m+1)) (Pm/X)^t E_m`.
  - The children are `m ∈ Ioc j T`. Those with `m > r` contribute 0. Those with `m ≤ r` give
    `(j+1)/(m(m+1)) (Pm/X)^t E_m` by the induction hypothesis.
  - The two index sets are disjoint subsets of `Ioc j r`. Compare with the `E` recursion,
    dropping `(j+1)/(r+1) ≥ 0`.
- **`E_le`.**
  - The `k = 1` factor is 1.
  - For `k ≥ 2`, `(k+k^t)/(k+1) ≤ exp((k^t - 1)/k)`.
  - `Σ_{k=2}^{r} k^{t-1} ≤ (r^t - 1)/t`, since `k^{t-1} ≤ (k^t - (k-1)^t)/t` for
    `t ∈ (0,1]` (MVT, or concavity of `x^t`).
  - `Σ_{k=2}^{r} 1/k ≥ log(r+1) - log 2`, from `log(1 + 1/k) ≤ 1/k`.
- **`long_sum_le`.**
  - Each term is at most `(∏q · r / X)^t / (∏q · r(r+1))`.
  - Sum over all `q ⊆ Ioo 0 r` with `Finset.prod_one_add`:
    `Σ_q ∏_{x∈q} x^{t-1} = ∏_{x<r} (1 + x^{t-1})`.
  - `E t r 0 = (1/(r+1)) ∏_{x<r} (1 + x^{t-1}) · (1 + r^{t-1})`.
  - So the sum is at most `X^{-t} E · r^{t-1}/(1 + r^{t-1}) ≤ X^{-t} E`.
- **`total_sum_eq`.** `Σ_q 1/∏q = ∏_{x ∈ Ioo 0 r} (1 + 1/x) = r` (telescoping).

## Count.lean

### `count_le`

Split `{b : len ≤ d}` according to whether `π = (pre a b L).prod ≤ X`, where `L = len a b`.
- **Small product.** `pre a b L ∈ Str X 0 1 (d+1)` (by `mem_Str`, `pre_isChain`), and `b`
  is determined by it (`eq_of_pre_len_eq`). So there are at most `card (Str X 0 1 (d+1))`
  such `b`.
- **Large product.**
  - Let `k` be the least index with `(pre a b (k+1)).prod > X`. Then `k < L ≤ d`.
  - `p = pre a b k ∈ Str X 0 1 d`, and `digit a b k > T' = max ⌊X/∏p⌋ (getLastD p 0)`.
  - Group by `p` and apply `window_card_le` with `T = T'` and `U = a` (`digit_le`):
    `count ≤ a/∏p · 1/(T'+1) + 1 = a · wt X 0 1 p + 1`.
  - Sum over `p ∈ Str X 0 1 d`, and use `card (Str d) ≤ card (Str (d+1))`.

### `occ_le`

Let `b` have `digit a b i = r`, and let `q = pre a b i`. All entries of `q` are `< r`, so
`i ≤ r - 1`.
- **Short (`∏q · r ≤ X`).**
  - Group by `q`, or equivalently by the finset `q.toFinset ⊆ Ioo 0 r`, whose sorted list
    is `q`.
  - `window_card_le` with `T = r - 1` and `U = r` gives at most `a/(∏q r(r+1)) + 1`.
  - `total_sum_eq` handles the main terms.
  - The number of short `q` is at most `card (Str X 0 1 (r+1))`, via `q ↦ q ++ [r]`.
- **Long.**
  - Take the first crossing `k ≤ i` and `p = pre a b k ∈ Str X 0 1 (r+1)`.
  - The next digit lies in `(T'', r]`, where `T'' = min(max ⌊X/∏p⌋ (last p)) r`.
  - `window_card_le` with `U = r` gives at most `a · wtR X r 0 1 p + 1`.

### `occ_ge`

- Disjoint cylinders `C(q.sort ++ [r])` for short `q ⊆ Ioo 0 r` lie inside the occupancy set.
- `cyl_card_ge` gives at least `a/(∏q r(r+1)) - 1` for each.
- Use `total_sum_eq` minus `long_sum_le`, and the same injection into `Str X 0 1 (r+1)`.

## Main.lean

Write `ℓ = log a`, `d = ⌊c√ℓ⌋`, `X = a e^{-3√ℓ}`, `ε = 1/√ℓ`, `κ = 1/c - c/2`,
`θ = min(1/2, κ/(2c))` and `λ = θ/d`.
- **Reductions.** Reduce to `0 < c` (replace `c` by `max c 1`). If `d = 0` the set is empty,
  since `len ≥ 1`.
- **Size requirements.** Need `ℓ ≥ 9`, so that `X ≥ 1`.
- **String term.** `2 card ≤ 2 X^{1+ε} e^{1+1/ε} ≤ 2e · a e^{-√ℓ}`, because
  `X^ε ≤ a^ε = e^{√ℓ}`.
- **First-crossing term.**
  - `Σ wt ≤ X^{-λ} B λ 0 d ≤ (d+1) exp(-λ log X + θ(d+1)/2 + dθ^2)`.
  - `-λ log X ≤ -θ√ℓ/c + 3θ/c`, using `d ≤ c√ℓ`.
  - The total exponent is at most `-θ√ℓ(κ - cθ) + 3θ/c + θ/2 ≤ -(θκ/2)√ℓ + C`.
- **Conclusion.** Take `η = min(θκ/2, 1)/2`. Eventually
  `(c√ℓ+1) e^C e^{-θκ√ℓ/2} + 2e e^{-√ℓ} ≤ e^{-η√ℓ}`, from limits of the form `x e^{-γx} → 0`.
- **`mean_lower`.** Pick `c < c' < √2` and apply `lower_tail` to `c'`:
  `meanLen ≥ c'√ℓ (1 - e^{-η√ℓ}) ≥ c√ℓ` eventually.
- **`card_coprimeNums_ge`.**
  - `φ(a) ∏_{p|a} p = a ∏_{p|a} (p-1)` (`Nat.totient_mul_prod_primeFactors`).
  - For any finset `S` of primes, `∏_{p∈S} (1 - 1/p) ≥ 1/(|S|+1)`, by induction removing
    the max, which is at least `|S|+1`.
  - `2^{|S|} ≤ ∏ p ≤ a`, so `|S| ≤ log₂ a`.
  - `card coprimeNums a = φ(a)` for `a ≥ 2`; the case `a = 1` holds directly.
- **`mean_lower_coprime`.** As for `mean_lower`; the exceptional set is at most
  `a e^{-η√ℓ} ≤ card · (log₂ a + 1) e^{-η√ℓ}`.

## Occupancy.lean

Take `X = √a`, `ρ = max(1, log r)` and `t = 1/ρ ∈ (0,1]`.
- From `occ_le`, `sum_wtR_le` (with `P = 1`, `j = 0`) and `occ_ge`:
  `|occ - a/(r+1)| ≤ a X^{-t} E + 2 card (Str √a 0 1 (r+1))`.
- `r^t ≤ e`, so by `E_le`: `(r+1) X^{-t} E ≤ 2 exp(-ℓ/(2ρ) + (e-1)ρ) ≤ 2 e^{-√ℓ/2}`.
  This uses `1 ≤ ρ ≤ 0.4√ℓ` (need `0.4√ℓ ≥ 1`) and `0.4(e-1) ≤ 0.75`.
- `card ≤ a^{3/4} e^3` (take `ε = 1/2` in `card_Str_le_exp`) and `r + 1 ≤ 2 e^{0.4√ℓ}`, so
  `2(r+1) card / a ≤ 4e^3 exp(-ℓ/4 + 0.4√ℓ) ≤ 4e^3 e^{-√ℓ/2}` for `√ℓ ≥ 3.6`.

## Gcd.lean (Lemma 11)

- Since `gcd(μ_i, A_i) = 1`: `g_{i+1} = gcd(a - q_i m_i, a) = gcd(q_i m_i, a) = g_i gcd(q_i μ_i, A_i) = g_i c_i`.
- `m_{i+1} = A_i % μ_i · g_i`, and `q_i = A_i / μ_i`.
- `m_{i+1} = 0` iff `μ_i ∣ A_i`, iff `μ_i = 1`.
- The budget identity telescopes, since `μ_{L-1} = 1`.
