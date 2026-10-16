import PierceMean.Count

/-! # Digit occupancy (paper, Proposition 10) -/

open Real

namespace PierceMean

/-- **Proposition 10.** Uniformly for `2 ≤ r ≤ exp(0.4 √(log a))`,
`occ_a(r) = a/(r+1) · (1 + O(exp(-√(log a)/2)))`. -/
theorem occupancy : ∃ C : ℝ, ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → ∀ r : ℕ, 2 ≤ r →
    log r ≤ 0.4 * √(log a) →
      |(occ a r : ℝ) - a / ((r : ℝ) + 1)| ≤ C * (a / ((r : ℝ) + 1)) * exp (-(√(log a) / 2)) := by
  sorry

end PierceMean
