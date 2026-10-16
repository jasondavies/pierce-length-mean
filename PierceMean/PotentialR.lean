import PierceMean.Strings

/-!
# Weighted sums over digit strings with digits capped at `r` (paper, Proposition 10)
-/

namespace PierceMean

/-- First-crossing weight with digits capped at `r`. -/
noncomputable def wtR (X : ℝ) (r j P : ℕ) (p : List ℕ) : ℝ :=
  ((j : ℝ) + 1) / (p.prod : ℝ) *
    (1 / (((min (max ⌊X / ((P : ℝ) * p.prod)⌋₊ (p.getLastD j)) r : ℕ) : ℝ) + 1) -
      1 / ((r : ℝ) + 1))

/-- `E t r j = ∏_{j < k ≤ r} (k + k^t)/(k + 1)`, the moment `𝔼[∏_{digits k ∈ (j, r]} k^t]`. -/
noncomputable def E (t : ℝ) (r j : ℕ) : ℝ :=
  ∏ k ∈ Finset.Ioc j r, (((k : ℝ) + (k : ℝ) ^ t) / ((k : ℝ) + 1))

theorem sum_wtR_le (X t : ℝ) (hX : 0 < X) (ht : 0 ≤ t) (r : ℕ) :
    ∀ (n j P : ℕ), 1 ≤ P → ∑ p ∈ Str X j P n, wtR X r j P p ≤ ((P : ℝ) / X) ^ t * E t r j := by
  sorry

theorem E_le (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (r : ℕ) (hr : 1 ≤ r) :
    E t r 0 ≤ Real.exp (((r : ℝ) ^ t - 1) / t - Real.log ((r : ℝ) + 1) + Real.log 2) := by
  sorry

/-- The cylinders `C(q, r)` with `∏ q · r > X` have total measure at most `X^{-t} E`. -/
theorem long_sum_le (X t : ℝ) (hX : 0 < X) (ht : 0 ≤ t) (r : ℕ) (hr : 1 ≤ r) :
    ∑ q ∈ (Finset.Ioo (0 : ℕ) r).powerset.filter (fun q : Finset ℕ => X < (∏ x ∈ q, (x : ℝ)) * r),
        1 / ((∏ x ∈ q, (x : ℝ)) * r * (r + 1)) ≤ X ^ (-t) * E t r 0 := by
  sorry

/-- The cylinders `C(q, r)` have total measure `1 / (r + 1)`. -/
theorem total_sum_eq (r : ℕ) (hr : 1 ≤ r) :
    ∑ q ∈ (Finset.Ioo (0 : ℕ) r).powerset, 1 / ((∏ x ∈ q, (x : ℝ)) * r * (r + 1)) = 1 / ((r : ℝ) + 1) := by
  sorry

end PierceMean
