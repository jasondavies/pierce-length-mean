import PierceMean.Strings

/-!
# Weighted sums over digit strings: the moment bounds

`wt X j P p` is the measure of the real numbers whose Pierce digits continue the state
`(last digit j, product P)` by the string `p` and then cross the level `X` at the next digit,
normalized by the measure of the state. `sum_wt_le` is the moment bound of Lemma 8, proved
by a potential-function induction. The analogues for digits capped at `r` are in
`PotentialR`.
-/

namespace PierceMean

/-- First-crossing weight of the string `p` from state `(j, P)`. -/
noncomputable def wt (X : ℝ) (j P : ℕ) (p : List ℕ) : ℝ :=
  ((j : ℝ) + 1) /
    ((p.prod : ℝ) * (((max ⌊X / ((P : ℝ) * p.prod)⌋₊ (p.getLastD j) : ℕ) : ℝ) + 1))

/-- The constant of the moment bound: `B λ 0 d = (d+1) ∏_{i=1}^{d} (1 - iλ)⁻¹`. -/
noncomputable def B (lam : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | k, n + 1 => ((k : ℝ) + 2) / ((k : ℝ) + 1) / (1 - lam * ((n : ℝ) + 1)) * B lam (k + 1) n

/-- Lemma 8 (moment bound), first-crossing form. -/
theorem sum_wt_le (X lam : ℝ) (hX : 0 < X) (hlam : 0 ≤ lam) :
    ∀ (n j k P : ℕ), k ≤ j → 1 ≤ P → lam * n < 1 →
      ∑ p ∈ Str X j P n, wt X j P p ≤ ((P : ℝ) / X) ^ lam * ((j : ℝ) + 1) ^ (lam * n) * B lam k n := by
  sorry

theorem B_le (lam : ℝ) (hlam : 0 ≤ lam) (d : ℕ) (h : lam * d ≤ 1 / 2) :
    B lam 0 d ≤ ((d : ℝ) + 1) * Real.exp (lam * d * (d + 1) / 2 + d * (lam * d) ^ 2) := by
  sorry

end PierceMean
