import PierceMean.Chain

/-! # Counting numerators in cylinders

The integer form of "an interval of length `ℓ` contains at most `aℓ + 1` fractions with
denominator `a`" (upper bound), and the exact description of cylinders (lower bound).
-/

namespace PierceMean

/-- Numerators whose first digits are `p` and whose next digit lies in `(T, U]` number at most
`(a / ∏ p) (1/(T+1) - 1/(U+1)) + 1`. -/
theorem window_card_le (a : ℕ) (p : List ℕ) (T U : ℕ) (hTU : T ≤ U) :
    ((((Finset.Icc 1 a).filter fun b => p.length < len a b ∧ pre a b p.length = p ∧
        T < digit a b p.length ∧ digit a b p.length ≤ U).card : ℕ) : ℝ) ≤
      a / (p.prod : ℝ) * (1 / ((T : ℝ) + 1) - 1 / ((U : ℝ) + 1)) + 1 := by
  sorry

/-- Every cylinder of a strictly increasing string of positive integers contains at least
`a · |C(p)| - 1` numerators, where `|C(p)| = 1 / (∏ p · (last p + 1))`. -/
theorem cyl_card_ge (a : ℕ) (p : List ℕ) (hp : List.IsChain (· < ·) (0 :: p)) (hne : p ≠ []) :
    (a : ℝ) / ((p.prod : ℝ) * ((p.getLast hne : ℝ) + 1)) - 1 ≤
      ((((Finset.Icc 1 a).filter fun b => p.length ≤ len a b ∧ pre a b p.length = p).card : ℕ) :
        ℝ) := by
  sorry

end PierceMean
