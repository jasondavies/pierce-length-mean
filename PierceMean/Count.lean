import PierceMean.Window
import PierceMean.Potential

/-! # The counting lemmas (paper, Lemma 7 and the counting in Proposition 10) -/

namespace PierceMean

/-- Lemma 7, with `a μ(Q_d > X)` in first-crossing form. -/
theorem count_le (a d : ℕ) (X : ℝ) (hX : 1 ≤ X) :
    ((((Finset.Icc 1 a).filter fun b => len a b ≤ d).card : ℕ) : ℝ) ≤
      a * ∑ p ∈ Str X 0 1 d, wt X 0 1 p + 2 * ((Str X 0 1 (d + 1)).card : ℝ) := by
  sorry

theorem occ_le (a r : ℕ) (X : ℝ) (hX : 1 ≤ X) (hr : 1 ≤ r) :
    (occ a r : ℝ) ≤
      a / ((r : ℝ) + 1) + a * ∑ p ∈ Str X 0 1 (r + 1), wtR X r 0 1 p +
        2 * ((Str X 0 1 (r + 1)).card : ℝ) := by
  sorry

theorem occ_ge (a r : ℕ) (X t : ℝ) (hX : 1 ≤ X) (ht : 0 ≤ t) (hr : 1 ≤ r) :
    a / ((r : ℝ) + 1) - a * (X ^ (-t) * E t r 0) - ((Str X 0 1 (r + 1)).card : ℝ) ≤
      (occ a r : ℝ) := by
  sorry

end PierceMean
