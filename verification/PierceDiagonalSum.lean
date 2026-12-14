module

public import PierceGap

/-!
# The diagonal, its error and the two large-gcd steps (4.10), (4.11), (4.14)
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

namespace Window

variable (W : Window ξ T) (ω : Weight N) (F : States n B)

/-- D_R in the common-residue representation. -/
def diagonal (R : ℕ) (c : Div n → ℝ) := Fourier.diagNorm (C := W.C) W.start R
  (weightedState F ξ T W.start c)

def sameDigit (a : ℕ) (c : Div n → ℝ) :=
  ∑ r : Div n, if keepFactor ξ T a r then
    push B (residual r) a (c (newIndex a r) • F r (W.start a)) else 0

theorem sameDigit_eq (a : ℕ) (c : Div n → ℝ) :
    W.sameDigit F a c =
      ∑ e : Edge n ξ T, push B e.den a (transportedTest F W.start c a e) := by
  rw [sameDigit,← selected_sum ξ T a (fun r t : Div n =>
    push B (residual r) a (c t • F r (W.start a)))]
  refine sum_congr rfl fun e _ => ?_
  simp only [transportedTest,selectVec]
  split
  · rfl
  · rw [map_zero]

/-- (4.10). The sum runs over every positive digit below R, including
the terms dropped by (3.1). Outside the bins the weight is zero. -/
theorem diagonal_sum (hn : 0 < n) (hf : confined Q F) (hb : Q*W.C ≤ B)
    (R : ℕ) (c : Div n → ℝ) :
    (∑ a : Fin W.C,
      (if 0 < a.val ∧ a.val < R then ((W.start a:ℝ)/(a.val * (R:ℝ)))^2 else 0) *
        ‖W.sameDigit F a c‖^2) = (W.diagonal F R c)^2 := by
  have hw : ∀ q : Fin W.C × Fin n, 0 ≤ averageWeight (digitWeight W.start R) q :=
    fun q => div_nonneg (digitWeight_bounds W.start (fun i _ => W.start_le i) R q.1).1
      (by positivity)
  rw [diagonal,Fourier.diagNorm,rms,sq_sqrt (sum_nonneg fun q _ =>
      mul_nonneg (hw q) (sq_nonneg _)),Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : 0 < a.val ∧ a.val < R
  · have he := push_diagonal univ
      (fun e : Edge n ξ T => transportedTest F W.start c a.val e) Edge.den hn h.1
      ((Nat.mul_le_mul_left _ a.isLt.le).trans hb) (fun e _ => residual_dvd _)
      (fun e _ => hf.test _ _ _ _)
    rw [ite_eq_left h,W.sameDigit_eq,he,← mul_assoc,← mul_div_assoc,mul_sum]
    exact sum_congr rfl fun z _ => by
      rw [weightedState_gcd]
      simp only [averageWeight,digitWeight,ite_eq_left h]
  simp [averageWeight,digitWeight,h]

/-- (4.11), with one term for every possible factor and input position. -/
theorem diagonal_bound (hn : 0 < n) (R : ℕ) (c : Div n → ℝ) :
    W.diagonal F R c ≤
      ∑ e : Edge n ξ T, |c e.dst| * peak W.C (F e.src) / e.h := by
  rw [diagonal,Fourier.diagNorm,subtractVec_eq]
  refine Fourier.diagonal_error hn _ (fun a _ => W.start_le a) R Edge.h Edge.factor
    (fun e a => c e.dst • subtractVec F W.start e a) ?_ _
    (fun _ => mul_nonneg (abs_nonneg _) (peak_pos ..)) ?_
  · intro e a ha
    rw [subtractVec_zero _ _ _ _ ha,smul_zero]
  intro e a
  rw [norm_smul,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  unfold subtractVec selectVec
  split
  · exact peak_bound _ ((W.start_le _).trans a.isLt.le)
  rw [norm_zero]
  exact peak_pos ..

/-- (4.14). Each element of Steps records the initial position and
two removed factors satisfying the two caps. -/
theorem two_plus (hn : 0 < n) (s : Scale ξ T) (hb : log B ≤ T^50)
    (hf : confined Q (W.advance ω W.plus F)) (ht : Q*W.C ≤ B)
    (R : ℕ) (c : Div n → ℝ) :
    ‖dotState (W.advance ω W.plus (W.advance ω W.plus F)) R c‖ ≤
      W.diagonal (W.advance ω W.plus F) R c +
        growth T (-0.0005) * ∑ i : Steps n ξ T, |c i.dst| * peak W.C (F i.src) := by
  have he := Fourier.ordered_plus (W.vectorAt ω F R) (fun i => ↑(c i.dst)) (W.penalty F)
    (W.diagonal (W.advance ω W.plus F) R c) (W.different ω F s hb R)
    (W.penalty_pos _) (sqrt_nonneg _) (W.equal_total ω hn hf ht R c)
  rw [W.blend_total] at he
  simp only [Complex.norm_real,Real.norm_eq_abs,penalty] at he
  refine he.trans (add_le_add le_rfl (le_of_eq ?_))
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm ..

end Window

end

end Paper
end PierceResidues
