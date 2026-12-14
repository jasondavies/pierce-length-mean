# Lean blueprint for the October 2026 paper

This blueprint describes the Lean formalization in `PierceLengthMean/` of the proved results in
`research/october/pierce-length-mean.tex`. The formalization uses no measure theory. Lengths of real cylinders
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

Module dependencies: `Defs` ← `Chain` ← {`Expansion`, `Gcd`, `Window`}; `Defs` ← `Strings` ←
{`PotentialW`, `PotentialR`} ← `Potential`; {`Window`, `Potential`} ← `Count` ←
{`Main`, `Occupancy`}. The root file `PierceLengthMean.lean` imports `Main`, `Occupancy`, `Gcd`
and `Expansion`.

## Defs.lean

The definitions shared with `Challenge.lean`: `rem`, `digit`, `len` (by well-founded recursion,
`len a (m+1) = len a (a % (m+1)) + 1`), `meanLen`, `coprimeNums`, `meanLenCoprime` and `occ`.
Also the internal definitions `pre` (`(List.range k).map (digit a b)`), `cQ` and `cP`.

## Chain.lean (paper Lemma 4)

- **`len` facts.**
  - `len a b` is the first index `i` with `m_i = 0`: `rem_pos_of_lt_len` and `rem_len`.
    Prove by strong induction on `b`, using `len_pos_eq` and `rem_succ_eq`
    (`rem a b (i+1) = rem a (a % b) i`).
  - `m` strictly decreases while it is positive (`rem_succ_lt`), hence `rem_le_of_le_len`.
  - `len_pos`: `1 ≤ b` gives `1 ≤ len a b`.
- **`rem_succ_mul_le`.** Write `a = q m + m'` with `m' < m`. Then `m'(q+1) = m'q + m' ≤ qm + m' = a`.
- **`digit_lt_digit`.** We have `m' = m_{i+1} > 0`. Then `(q+1) m' ≤ a` gives `a / m' ≥ q + 1`.
  `digit_strictMonoOn` iterates this: `i < j < len a b` gives `q_i < q_j`.
- **`digit_pos`.** `m_i ≤ b ≤ a` and `m_i > 0`.
- **`digit_le`.** `q_i ≤ a`; this is just `Nat.div_le_self`.
- **`conv_identity`.** By induction on `i`:
  `a P_{i+1} - b Q_{i+1} = q_i (a P_i - b Q_i) + (-1)^i a = (-1)^i (a - q_i m_i) = (-1)^{i+2} m_{i+1}`.
  This uses `a = q_i m_i + a % m_i`, which also holds when `m_i = 0` in Lean.
- **Convergents of a list.** `cQ_congr`/`cP_congr` (the convergents at `k` depend only on the
  first `k` digits), `cQ_getD_prod` (`Q_k` of a list `p` of length `k` is `p.prod`) and `cQ_pos`.
- **Prefixes.** `pre_length`, `pre_succ`, `pre_getD`, `pre_getLastD`, and `pre_isChain`: the
  digits form a strictly increasing chain starting above 0.
- **`eq_of_pre_len_eq`.** For `b ≤ a`, the full digit string determines `b`.
  - The lengths agree, so the digits agree for `i < L` (via `pre_getD`).
  - Hence `cQ` and `cP` agree at `L`.
  - The identity with `m_L = 0` gives `a P = b Q = b' Q`.
  - `Q > 0` because all digits of `b` are `≥ 1` (`cQ_pos`, `digit_pos`).

## Expansion.lean

Checks that `len` is the length of the standard Pierce expansion.
- **`cQ_digit_eq_prod`.** `Q_k = ∏_{j<k} q_j`, as rationals.
- **`conv_ratio`.** For `k ≤ len a b`, `P_k / Q_k = Σ_{i<k} (-1)^i / (q_0 ⋯ q_i)`, by induction
  on `k` from the convergent recursions.
- **`pierce_expansion`.** For `1 ≤ b ≤ a`, `b / a = Σ_{i<L} (-1)^i / (q_0 ⋯ q_i)`: take
  `k = L` in `conv_ratio` and use `conv_identity` with `m_L = 0`, so `a P_L = b Q_L`.
- **`last_digit_gap`.** If `2 ≤ L`, then `q_{L-2} + 2 ≤ q_{L-1}`. With `k = L - 2`, `m = m_k`,
  `m' = m_{k+1}`: `m_{k+2} = 0` gives `a = c m'`, and `a = q_k m + m'` with `m' < m`, so
  `q_{k+1} = c > q_k + 1`.
- Strict monotonicity of the digits (`digit_strictMonoOn`) is proved in `Chain.lean`.

## Gcd.lean (Lemma 11)

Definitions: `gg a b i = g_i = gcd(m_i, a)`, `mu a b i = μ_i = m_i / g_i`,
`AA a b i = A_i = a / g_i` and `cc a b i = c_i = gcd(q_i, A_i)`. Basic facts: `gg_pos`,
`rem_eq_mu_mul`, `a_eq_AA_mul`, `coprime_mu_AA` (`gcd(μ_i, A_i) = 1` for `a > 0`), `mu_pos`,
`cc_pos`, `digit_eq_div` (`q_i = A_i / μ_i`) and `rem_succ_eq_mod` (`m_{i+1} = (A_i % μ_i) g_i`).
- **`gcd_mod_eq`.** If `gcd(μ, A) = 1`, then `gcd(A % μ, A) = gcd(A / μ, A)`.
- **`cc_dvd_mod`.** `c_i ∣ A_i % μ_i`, since `c_i` divides `A_i` and `A_i / μ_i`.
- **`gcd_step`** (Lemma 11(i)). For `a > 0` and every index `i` (no `i < len a b` hypothesis):
  `g_{i+1} = g_i c_i`, `A_{i+1} = A_i / c_i`, `μ_{i+1} = (A_i % μ_i) / c_i` and
  `q_i = A_i / μ_i`. Indeed `g_{i+1} = gcd((A_i % μ_i) g_i, A_i g_i) = g_i gcd(A_i % μ_i, A_i)`,
  and `gcd(A_i % μ_i, A_i) = gcd(q_i, A_i) = c_i` by `gcd_mod_eq`.
- **`stop_iff`** (Lemma 11(ii)). For `a > 0` and every `i`: `m_{i+1} = 0` iff `μ_i ∣ A_i`,
  iff `μ_i = 1` (coprimality).
- **`budget`** (Lemma 11(iii)). For `1 ≤ b ≤ a`,
  `Σ_{i < L-1} (log(μ_i / (A_i % μ_i)) + log c_i) = log μ_0 ≤ log a`.
  By `gcd_step` and `cc_dvd_mod`, `A_i % μ_i = μ_{i+1} c_i`, so each term is
  `log μ_i - log μ_{i+1}`. The sum telescopes, and `μ_{L-1} = 1` by `stop_iff` and `rem_len`.

## Window.lean

### `window_card_le`

Let `k = p.length`, and let `b` lie in the set.
- By `conv_identity` at `k`: `b Q = a P + (-1)^k m_k` (in ℤ), where `Q = p.prod` and
  `P = cP (fun i => p.getD i 0) k`. Use `cQ_getD_prod` with `cQ_congr`, and `cP_congr`, to
  replace `digit a b` by `p`.
- The window condition gives:
  - `T < a / m_k`, so `(T+1) m_k ≤ a`;
  - `a / m_k ≤ U`, so `a < (U+1) m_k`;
  - and `m_k > 0`.
- So `m_k ∈ (a/(U+1), a/(T+1)]`.
- Hence `b Q` lies in a real interval of length `ℓ = a(1/(T+1) - 1/(U+1))` whose position
  depends only on `(a, p)` (the sign is `(-1)^k`).
- Distinct `b` give values of `b Q` that differ by at least `Q`.
- So the count is at most `ℓ/Q + 1` (`card_le_of_window`, mapping `b` into an integer interval).
- If `p.prod = 0`, the set is empty: digits are `≥ 1` for `b ≤ a` (`window_pre_prod_pos`).

### `cyl_card_ge` (converse)

Let `p = [q_0, …, q_{k-1}]` be strictly increasing from 0. For an integer `b`, define
`μ_i = (-1)^i (b Q_i - a P_i)` (`cylMu`), using the convergents of `p`.

**Algebra.** `μ_{i+1} = a - q_i μ_i` (`cylMu_succ`).

**Claim** (`cyl_mem`). If `0 < μ_k` and `μ_k (q_{k-1} + 1) < a`, then for every `i < k`:
- `0 < μ_i`;
- `q_i μ_i < a < (q_i + 1) μ_i`, so `a / μ_i = q_i` and `a % μ_i = μ_{i+1}`.

Prove this by downward induction, with the one-step arithmetic in `step_arith`. Given
`0 < μ_{i+1}` and `μ_{i+1}(q_i + 1) < a`:
- `μ_i = (a - μ_{i+1})/q_i`, which gives the strict bounds;
- then `μ_i (q_{i-1} + 1) ≤ μ_i q_i < a`.

**Consequences.**
- By forward induction, `rem a b i = μ_i` and `digit a b i = q_i` for `i ≤ k`.
- So `k ≤ len` and `pre a b k = p`.
- Also `b = μ_0 ∈ [1, a]`.

**Counting.** The integers `b` with `b Q ∈ (aP, aP + a/(q_{k-1}+1))` (or the mirrored interval,
depending on parity) number at least `ℓ/Q - 1`, where `ℓ = a/(last + 1)` (`card_Icc_window_ge`).

## Strings.lean (Lemma 6)

- **`Str` membership.** `[] ∈ Str _ _ _ (n+1)` (`nil_mem_Str`), and `m :: p ∈ Str X j P (n+1)`
  iff `j < m ≤ ⌊X/P⌋` and `p ∈ Str X m (P m) n` (`cons_mem_Str`). `Str_mono`: `Str` grows
  with `n`.
- **`mem_Str`.** Induction on `p`. For `m :: p'` we have
  `P m ≤ P m (prod p') ≤ X` because `prod p' ≥ 1`: all entries exceed `m ≥ 1`.
- **`card_Str_le` (Rankin, by induction on `n`).**
  - Let `R(j) = ∏_{m ∈ Ioc j N} (1 + f m)`, with `f m = m^{-(1+ε)}` and `N = ⌊X⌋`.
  - Then `card (Str X j P (n+1)) ≤ 1 + Σ_{m ∈ Ioc j ⌊X/P⌋} card (Str X m (P m) n)`.
  - The induction hypothesis gives `card(Str X m (Pm) n) ≤ (X/(Pm))^{1+ε} R(m)`, and
    `(X/(Pm))^{1+ε} = (X/P)^{1+ε} f m`.
  - The children `m` satisfy `m ≤ ⌊X/P⌋ ≤ N`.
  - Telescoping identity (`prod_telescope`): `R(j) = 1 + Σ_{m ∈ Ioc j N} f(m) R(m)`. Prove by
    induction on `N - j`, using `R(m-1) = (1 + f m) R(m)`.
  - Also `1 ≤ (X/P)^{1+ε}`.
- **`card_Str_le_exp`.** `card (Str X 0 1 n) ≤ X^{1+ε} e^{1+1/ε}` for `X ≥ 1`.
  - `R(0) ≤ exp(Σ_{m=1}^{N} m^{-1-ε})`.
  - `Σ_{m=1}^{N} m^{-1-ε} ≤ 1 + 1/ε` (`sum_rpow_le`): `key_ineq` gives
    `ε (x+1)^{-1-ε} ≤ x^{-ε} - (x+1)^{-ε}` for `x > 0`, which telescopes. It follows from
    `log((x+1)/x) ≥ 1/(x+1)` and `add_one_le_exp`.

## PotentialW.lean (Lemma 8)

### `wt` recursion

`wt X j P (m :: p) = (j+1)/(m(m+1)) * wt X m (P*m) p` (`wt_cons`). This follows from
`getLastD_cons` and `prod_cons`. Also `wt_nil`, and `sum_Str_succ` splits a sum over
`Str X j P (n+1)` into the root and the children.

### `sum_wt_le` (induction on `n`, generalizing `j k P`)

`Σ_{p ∈ Str X j P n} wt X j P p ≤ (P/X)^λ (j+1)^{λn} B λ k n` for `k ≤ j`, `1 ≤ P`, `λn < 1`.

Let `T = ⌊X/P⌋` and `s = λ(n+1)`. Then `Σ_{Str (n+1)} = wt [] + Σ_{m ∈ Ioc j T} (j+1)/(m(m+1)) Σ_{Str X m (Pm) n}`.
Apply the induction hypothesis with `k+1 ≤ m`.

- **Case `T ≤ j`.**
  - `wt [] = 1` and there are no children.
  - `X/P < j+1`, so `(P/X)^λ (j+1)^λ ≥ 1`. The other factors are `≥ 1`
    (`one_le_B`, `(j+1)^{λn} ≥ 1`).
- **Case `T > j`.**
  - `wt [] = (j+1)/(T+1)` and `P(T+1) > X`.
  - Each child gets the factor `(Pm/X)^λ (m+1)^{λn} B(k+1,n)`, and
    `m^λ (m+1)^{λn} ≤ (m+1)^s`.
  - Bound `wt []` by `(j+1)/(T+1) · (P(T+1)/X)^λ (T+2)^{λn} B(k+1,n)`.
  - Key finite inequality (`wt_key_ineq`), for `j < T` and `0 ≤ s < 1`:
    `Σ_{m=j+1}^{T} (j+1)(m+1)^s/(m(m+1)) + (j+1)(T+2)^s/(T+1) ≤ (j+2)(j+1)^{s-1}/(1-s)`.
    Proof:
    - `(m+1)/m ≤ (j+2)/(j+1)` and `(j+1)/(T+1) ≤ (j+2)/(T+2)`;
    - `n^{s-2} ≤ ((n-1)^{s-1} - n^{s-1})/(1-s)` for `n ≥ 2` (`rpow_tel`), which telescopes
      (`tel_sum`);
    - the tail satisfies `(T+2)^{s-1} ≤ (T+1)^{s-1}/(1-s)`.
  - Finally `(j+2)/(j+1) ≤ (k+2)/(k+1)` since `k ≤ j`, which matches the recursion for `B`.

### `B_le`

- `B λ 0 d = (d+1) ∏_{i=1}^d (1 - iλ)^{-1}`. More generally, `B_le_gen` proves
  `B λ k n ≤ (k+n+1)/(k+1) · exp(λ n(n+1)/2 + n(λn)^2)` when `λn ≤ 1/2`.
- Use `1/(1-x) ≤ exp(x + x^2)` for `0 ≤ x ≤ 1/2` (`inv_one_sub_le_exp`).
- `Σ_{i≤d} iλ = λ d(d+1)/2` and `Σ (iλ)^2 ≤ d(λd)^2`.
- `B_le` is the case `k = 0`: `B λ 0 d ≤ (d+1) exp(λd(d+1)/2 + d(λd)^2)`.

## PotentialR.lean (Proposition 10)

- **`wtR` recursion.** `wtR_cons`, the same as for `wt`.
- **Case `j ≥ r`.** Every `wtR` is 0, since `min(…, r) = r` (`wtR_eq_zero`, `sum_wtR_eq_zero`,
  using `le_getLastD_of_mem_Str`).
- **`E` recursion (`E_rec`), for `j ≤ r`.**
  `E t r j = Σ_{m ∈ Ioc j r} (j+1)/(m(m+1)) m^t E t r m + (j+1)/(r+1)`.
  Proof by downward induction, using `E_succ` (`E_j = E_{j+1} · ((j+1) + (j+1)^t)/(j+2)`) and
  `(j+1)/(m(m+1)) = (j+1)/(j+2) · (j+2)/(m(m+1))`.
- **`sum_wtR_le` (induction on `n`).**
  `Σ_{p ∈ Str X j P n} wtR X r j P p ≤ (P/X)^t E t r j` for `1 ≤ P`.
  - The first term `(j+1)(1/(T''+1) - 1/(r+1))` equals `Σ_{m ∈ Ioc (max T j) r} (j+1)/(m(m+1))`,
    where `T'' = min(max T j, r)` (`telescope_min`).
  - Each such `m` has `Pm > X`, so the summand is at most `(j+1)/(m(m+1)) (Pm/X)^t E_m`
    (`E_nonneg_one_le`: `E ≥ 1`).
  - The children are `m ∈ Ioc j T`. Those with `m > r` contribute 0. Those with `m ≤ r` give
    `(j+1)/(m(m+1)) (Pm/X)^t E_m` by the induction hypothesis.
  - The two index sets are disjoint subsets of `Ioc j r`. Compare with the `E` recursion,
    dropping `(j+1)/(r+1) ≥ 0`.
- **`E_le`.** For `t ∈ (0,1]` and `r ≥ 1`,
  `E t r 0 ≤ exp((r^t - 1)/t - log(r+1) + log 2)`, i.e. `E t r 0 ≤ 2/(r+1) · exp((r^t-1)/t)`
  (`E_le_aux`, by induction on `r` with `E_zero_succ`).
  - Step (`step_ineq`): `(k + k^t)/k ≤ exp((k^t - (k-1)^t)/t)` for `k ≥ 1`, from Bernoulli's
    inequality `(1 - 1/k)^t ≤ 1 - t/k` and `1 + x ≤ e^x`.
  - Then `(k + k^t)/(k+1) = k/(k+1) · (k + k^t)/k`; the factors `k/(k+1)` telescope to
    `2/(r+1)` (the base case is `r = 1`, `E = 1`), and the exponents telescope to `(r^t-1)/t`.
- **`long_sum_le`.**
  - Each term is at most `(∏q · r / X)^t / (∏q · r(r+1))`.
  - Sum over all `q ⊆ Ioo 0 r` with `Finset.prod_one_add`:
    `Σ_q ∏_{x∈q} x^{t-1} = ∏_{x<r} (1 + x^{t-1})`.
  - `E t r 0 = (1/(r+1)) ∏_{x<r} (1 + x^{t-1}) · (1 + r^{t-1})` (`E_zero_mul`).
  - So the sum is at most `X^{-t} E · r^{t-1}/(1 + r^{t-1}) ≤ X^{-t} E`.
- **`total_sum_eq`.** `Σ_q 1/∏q = ∏_{x ∈ Ioo 0 r} (1 + 1/x) = r` (telescoping,
  `prod_Ioc_one_add_inv`), so the cylinders `C(q, r)` have total measure `1/(r+1)`.

## Potential.lean

Only aggregates `PotentialW` and `PotentialR` for `Count.lean`; it has no declarations.

## Count.lean

Helpers: `cnt_pre_zero`, `cnt_mem_pre`, `cnt_pre_prod_succ_real`, `cnt_getLastD_lt_digit`,
`cnt_succ_le_digit` (`q_i ≥ i + 1`), `cnt_first_cross`, `cnt_max_lt_digit`,
`cnt_sort_prod_real`, `cnt_sort_chain`, `cnt_sort_mem_Str`, `cnt_mem_Icc_of_filter`,
`cnt_short_card_le` and `cnt_pre_eq_append`.

### `count_le` (Lemma 7)

Split `{b : len ≤ d}` according to whether `π = (pre a b L).prod ≤ X`, where `L = len a b`.
- **Small product.** `pre a b L ∈ Str X 0 1 (d+1)` (by `mem_Str`, `pre_isChain`), and `b`
  is determined by it (`eq_of_pre_len_eq`). So there are at most `card (Str X 0 1 (d+1))`
  such `b`.
- **Large product.**
  - Let `k` be the least index with `(pre a b (k+1)).prod > X` (`cnt_first_cross`).
    Then `k < L ≤ d`.
  - `p = pre a b k ∈ Str X 0 1 d`, and `digit a b k > T' = max ⌊X/∏p⌋ (getLastD p 0)`
    (`cnt_max_lt_digit`).
  - Group by `p` and apply `window_card_le` with `T = T'` and `U = max T' a` (`digit_le`):
    `count ≤ a/∏p · 1/(T'+1) + 1 = a · wt X 0 1 p + 1`.
  - Sum over `p ∈ Str X 0 1 d`, and use `card (Str d) ≤ card (Str (d+1))` (`Str_mono`).

### `occ_le`

Let `b` have `digit a b i = r`, and let `q = pre a b i`. All entries of `q` are `< r`, so
`i ≤ r - 1`.
- **Short (`∏q · r ≤ X`).**
  - Group by `q`, or equivalently by the finset `q.toFinset ⊆ Ioo 0 r`, whose sorted list
    is `q`.
  - `window_card_le` with `T = r - 1` and `U = r` gives at most `a/(∏q r(r+1)) + 1`.
  - `total_sum_eq` handles the main terms.
  - The number of short `q` is at most `card (Str X 0 1 (r+1))` (`cnt_short_card_le`), via
    the injection `s ↦ s.sort` (`cnt_sort_mem_Str`).
- **Long.**
  - Take the first crossing `k ≤ i` and `p = pre a b k ∈ Str X 0 1 (r+1)`.
  - The next digit lies in `(T'', r]`, where `T'' = min(max ⌊X/∏p⌋ (last p)) r`.
  - `window_card_le` with `U = r` gives at most `a · wtR X r 0 1 p + 1`.

### `occ_ge`

- Disjoint cylinders `C(q.sort ++ [r])` for short `q ⊆ Ioo 0 r` lie inside the occupancy set.
- `cyl_card_ge` gives at least `a/(∏q r(r+1)) - 1` for each.
- Use `total_sum_eq` minus `long_sum_le`, and the same injection into `Str X 0 1 (r+1)`.

## Main.lean (Theorem 1 and Corollary 2)

Write `ℓ = log a`, `s = √ℓ`, `d = ⌊cs⌋₊`, `X = exp(s^2 - 3s) = a e^{-3s}`, `κ = 1/c - c/2`,
`θ = min(1/2, κ/(2c))` and `λ = θ/d`.
- **Reduction (`lower_tail`).** It suffices to treat `1 ≤ c < √2`
  (`lower_tail_of_one_le`): replace `c` by `max c 1`, which is still `< √2`, and the filtered
  set only grows.
- **Size requirements.** Need `s ≥ 3`. Then `X ≥ 1`, and `cs ≥ 3` gives `d ≥ 1`, so there is
  no `d = 0` case.
- **Deterministic bound (`count_bound`).** From `count_le`,
  `#{b : len ≤ cs} ≤ a ((cs+1) exp(-(θκ/2)s + 3θ/c + θ/2) + 2 e^{-s})`.
- **String term (`card_Str_bound`).** `card (Str X 0 1 n) ≤ e^{s^2} e^{-s} = a e^{-s}`:
  `card_Str_le_exp` with `ε = 1/s` gives `X^{1+1/s} e^{1+s} = exp(s^2 - s - 2)`.
- **First-crossing term (`sum_wt_bound`).**
  - `Σ wt ≤ X^{-λ} B λ 0 d ≤ (d+1) exp(-λ log X + θ(d+1)/2 + dθ^2)` (`sum_wt_le`, `B_le`).
  - `-λ log X ≤ -θs/c + 3θ/c`, using `d ≤ cs`.
  - The total exponent is at most `-θs(κ - cθ) + 3θ/c + θ/2 ≤ -(θκ/2)s + C` with
    `C = 3θ/c + θ/2`, since `cθ ≤ κ/2`.
- **Conclusion.** Take `η = min(θκ/2, 1)/2`. By `poly_le_exp` (a polynomial
  `A s^2 + B s + C'` with `B, C' ≥ 0` is eventually `≤ exp(ηs)`, from `x^3/6 ≤ e^x`),
  eventually `c e^C s + (e^C + 2) ≤ e^{ηs}`. Then `final_ineq` gives
  `(cs+1) e^{-(θκ/2)s + C} + 2 e^{-s} ≤ e^{-ηs}`. `tendsto_sqrt_log` turns "eventually in
  `s`" into "eventually in `a`".
- **`mean_lower`.** `exists_c'` picks `c' = (max c 0 + √2)/2 < √2` and
  `δ = (√2 - max c 0)/2 > 0`, and `lower_tail` is applied to `c'`. `sum_len_ge` gives
  `Σ len ≥ c's(|T| - N)`, where `N` is the number of `b` with `len ≤ c's`; `sum_len_ge_of_tail`
  turns `N ≤ |T| R e^{-ηs}` and `c'R ≤ δ e^{ηs}` (eventually, by `poly_le_exp`) into
  `Σ len ≥ cs|T|`. Here `T = Icc 1 a` and `R = 1`.
- **`card_coprimeNums_ge`.** `a ≤ card (coprimeNums a) · (log₂ a + 1)`.
  - `card_coprimeNums_eq`: `card (coprimeNums a) = φ(a)` for all `a`
    (`Nat.filter_coprime_Ico_eq_totient`).
  - `le_totient_mul`: `a ≤ φ(a)(ω(a) + 1)`, from `φ(a) ∏_{p|a} p = a ∏_{p|a} (p-1)`
    (`Nat.totient_mul_prod_primeFactors`) and `prod_le_card_mul_prod_sub`:
    `∏_{p∈S} p ≤ (|S|+1) ∏_{p∈S} (p-1)` when all elements are `≥ 2`, by induction removing
    the max, which is at least `|S|+1`.
  - `card_primeFactors_le_logb`: `2^{ω(a)} ≤ ∏ p ≤ a`, so `ω(a) ≤ log₂ a`.
- **`mean_lower_coprime`.** As for `mean_lower` with `T = coprimeNums a`; the exceptional set
  is at most `a e^{-ηs} ≤ card · (log₂ a + 1) e^{-ηs}`, so `R = log₂ a + 1 = s^2/log 2 + 1`.

## Occupancy.lean (Proposition 10)

Take `a ≥ e^{13}` (so `ℓ ≥ 13` and `s = √ℓ ≥ 3.6`), `2 ≤ r` with `log r ≤ 0.4 s`,
`X = √a`, `ρ = max(1, log r)` and `t = 1/ρ ∈ (0,1]`.
- From `occ_le`, `sum_wtR_le` (with `P = 1`, `j = 0`) and `occ_ge`:
  `|occ - a/(r+1)| ≤ a X^{-t} E + 2 card (Str √a 0 1 (r+1))`.
- `occ_T1`: `r^t ≤ e`, so by `E_le` and `occ_exponent`:
  `a X^{-t} E ≤ 2 a/(r+1) · exp(-ℓ/(2ρ) + (e-1)ρ) ≤ 2 a/(r+1) · e^{-s/2}`.
  This uses `1 ≤ ρ ≤ 0.4s`, so `ℓ/(2ρ) ≥ 1.25 s`, and `(e-1)ρ ≤ 0.75 s`.
- `occ_T2`: `card ≤ a^{3/4} e^3` (take `ε = 1/2` in `card_Str_le_exp`) and
  `r + 1 ≤ 2 e^{0.4s}`, so `2 card ≤ 4e^3 · a/(r+1) · e^{-s/2}` for `s ≥ 3.6`.
- **`occupancy_explicit`.** For `a ≥ ⌈e^{13}⌉₊`, `2 ≤ r` and `log r ≤ 0.4 s`:
  `|occ a r - a/(r+1)| ≤ (2 + 4e^3) · a/(r+1) · e^{-s/2}`.
- **`occupancy_small`.** The original asymptotic with the smaller explicit threshold.

The wider result uses `s ≥ 64`, `log r ≤ 0.6s`, and `X = exp(s² - 4s)`.
- `occ_wide_exponent`: `(e-1)ρ ≤ 1.05s` and `(s²-4s)/ρ ≥ 1.55s`, hence
  the same tail error `2 a/(r+1) exp(-s/2)`.
- `card_Str_le_exp` with `ε = 1/s` gives `card ≤ exp(s²-2s-3) ≤ a exp(-2s)`.
  Since `r+1 ≤ 2 exp(0.6s)`, the relative counting error is at most `4 exp(-1.4s)`.
- **`occupancy_wide_explicit`.** Constant `6`, threshold `a ≥ ceil(exp 4096)`, range
  `log r ≤ 0.6 sqrt(log a)`, and relative error `exp(-sqrt(log a)/2)`.
- **`occupancy`.** The wider asymptotic, with `C = 6` and `a₀ = ceil(exp 4096)`.

## Information.lean (new distribution research)

These general finite lemmas support `research/october/digit-law-transition.tex`; the application
to Pierce pattern intervals and the Gaussian limit are not yet formalized.

- `deficit_eq_half_abs`: for equal-mass laws, the sum of positive deficits equals
  half the sum of absolute differences.
- `deficit_upper`: when `sum q = 1`, `p,q ≥ 0`, and each deficit is at most `δ`,
  total deficit is at most `sum_{q < τ} q + δ/τ` for every `τ > 0`.
- `deficit_lower`: if `p` has support size at most `A`, total deficit is at least
  `sum_{q < τ} q - Aτ` for every `τ ≥ 0`.

Take `δ=1/a`, and `τ=exp(h)/a` or `exp(-h)/a`, respectively, to obtain the
information sandwich in the research draft. Its Pierce application uses the exact
pattern mass `q(S)=1/((R+1) prod S)` and one-point interval discrepancy.
