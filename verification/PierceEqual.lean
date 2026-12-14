module

public import PierceRange

/-!
# Equal last digits as an average over one common residue
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B j X : ℕ} {ξ T σ M b : ℝ}

variable {Q : ℕ} {F : States n B}

namespace Window

variable (W : Window ξ T) (ω : Weight N)

theorem pulse_sq (ha : a ∈ W.useAt R) :
    ‖W.pulse R a * ω a‖ ^ 2 * a ≤ digitWeight W.start R a := by
  obtain ⟨hp,hr,_⟩ := W.mem_use ha
  rw [norm_mul,ω.unit _ hp,mul_one,digitWeight,ite_eq_left ⟨hp,hr⟩,pulse,ite_eq_left ha,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (by positivity) (W.size _)) 2) (by positivity)

theorem equal_energy (hn : 0 < n) (hf : confined Q (W.advance ω W.plus F))
    (hb : Q*W.C ≤ B) (R : ℕ) (c : Div n → ℝ) (a : Fin W.C) :
    ‖Fourier.blend (W.vectorAt ω F R) (fun i => ↑(c i.dst)) a‖^2 ≤
      ∑ z : Fin n, averageWeight (digitWeight W.start R) (a,z) *
        ‖weightedState (W.advance ω W.plus F) ξ T W.start c (a,z)‖^2 := by
  rw [blend_form]
  by_cases ha : a.val ∈ W.useAt R
  · let v := fun e : Edge n ξ T => transportedTest (W.advance ω W.plus F) W.start c a.val e
    have he := push_diagonal univ v Edge.den hn (W.mem_use ha).1
      ((Nat.mul_le_mul_left _ a.isLt.le).trans hb) (fun e _ => residual_dvd _)
      (fun e _ => hf.test _ _ _ _)
    rw [norm_smul,mul_pow]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_restrict ..) 2)
      (sq_nonneg _)).trans ?_
    rw [he,← mul_assoc,← mul_div_assoc,mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [weightedState_gcd]
    change _ ≤ digitWeight W.start R a / n * _
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (W.pulse_sq ω ha) (by positivity)) (sq_nonneg _)
  · rw [pulse,ite_eq_right ha,zero_mul,zero_smul,norm_zero,zero_pow (by decide)]
    exact sum_nonneg fun _ _ => mul_nonneg
      (div_nonneg (digitWeight_bounds W.start (fun i _ => W.start_le i) R a).1 (by positivity))
      (sq_nonneg _)

theorem equal_total (hn : 0 < n) (hf : confined Q (W.advance ω W.plus F))
    (hb : Q*W.C ≤ B) (R : ℕ) (c : Div n → ℝ) :
    (∑ a, ‖Fourier.blend (W.vectorAt ω F R) (fun i => ↑(c i.dst)) a‖^2) ≤
      (Fourier.diagNorm (n := n) (C := W.C) W.start R
        (weightedState (W.advance ω W.plus F) ξ T W.start c))^2 := by
  have hw : ∀ q : Fin W.C × Fin n, 0 ≤ averageWeight (digitWeight W.start R) q :=
    fun q => div_nonneg (digitWeight_bounds W.start (fun i _ => W.start_le i) R q.1).1
      (by positivity)
  rw [Fourier.diagNorm,rms,sq_sqrt (sum_nonneg fun e _ => mul_nonneg (hw e) (sq_nonneg _)),
    Fintype.sum_prod_type]
  exact sum_le_sum fun a _ => W.equal_energy ω hn hf hb R c a

end Window


end

end Paper
end PierceResidues
