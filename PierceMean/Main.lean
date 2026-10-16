import PierceMean.Count

/-! # Main results (paper, Theorem 1 and Corollary 2) -/

open Real Filter

namespace PierceMean

/-- **Theorem 1.** For `c < √2`, all but `a · exp(-η √(log a))` numerators have
`L(b, a) > c √(log a)`, for every large `a`. -/
theorem lower_tail {c : ℝ} (hc : c < √2) :
    ∃ η > 0, ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
      ((((Finset.Icc 1 a).filter fun b => (len a b : ℝ) ≤ c * √(log a)).card : ℕ) : ℝ) ≤
        a * exp (-(η * √(log a))) := by
  sorry

/-- `a ≤ φ(a) (log₂ a + 1)`, in the form needed for the coprime average. -/
theorem card_coprimeNums_ge (a : ℕ) (ha : 1 ≤ a) :
    (a : ℝ) ≤ ((coprimeNums a).card : ℝ) * (logb 2 a + 1) := by
  sorry

/-- **Corollary 2.** `Q(a) ≥ (√2 - o(1)) √(log a)`. -/
theorem mean_lower {c : ℝ} (hc : c < √2) : ∀ᶠ a : ℕ in atTop, c * √(log a) ≤ meanLen a := by
  sorry

/-- **Corollary 2**, coprime numerators. -/
theorem mean_lower_coprime {c : ℝ} (hc : c < √2) :
    ∀ᶠ a : ℕ in atTop, c * √(log a) ≤ meanLenCoprime a := by
  sorry

end PierceMean
