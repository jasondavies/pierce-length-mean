module

public import PierceBlend

/-!
# Support and cutoffs for the ordered products
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B j X : ℕ} {ξ T σ M b : ℝ}

variable {Q C k : ℕ} {f : Div n → Space B} {F : States n B}

theorem Supports.restrict {g : Space B} (h : Supports n Q g) (p : ℕ → Prop) :
    Supports n Q (restrictMap B p g) := by
  rintro ⟨d,x⟩ he
  obtain ⟨hd,hb⟩ := mem_region.mp (entry_mem he)
  change row (restrictMap B p g) d x ≠ 0 at he
  rw [row_restrict _ _ hd hb] at he
  split at he
  · exact h _ he
  · exact False.elim (he rfl)

def confined (Q : ℕ) (F : States n B) := ∀ r R, Supports (residual r) Q (F r R)

theorem confined.test (hf : confined Q F) (Y : ℕ → ℕ) (c : Div n → ℝ)
    (a : ℕ) (e : Edge n ξ T) : Supports e.den Q (transportedTest F Y c a e) := by
  rw [transportedTest,selectVec]
  split
  · rw [← real_to_complex]
    exact (hf _ _).smul _
  · exact supports_zero _ _ _

theorem weightedState_gcd (F : States n B) (Y : ℕ → ℕ) (c : Div n → ℝ)
    (q : Fin C × Fin n) :
    weightedState F ξ T Y c q =
    ∑ e : Edge n ξ T, (mult (e.den.gcd q.1) q.2:ℂ) • transportedTest F Y c q.1 e := by
  rw [weightedState_eq]
  refine sum_congr rfl fun e _ => ?_
  rw [transportedTest,selectVec]
  split
  next h => rw [← h]; rfl
  next => simp

namespace Window

variable (W : Window ξ T) (ω : Weight N) (e : Edge n ξ T) (p : Mode)

theorem single_support (hf : confined Q F) (R a : ℕ) (ha : a ∈ W.useAt R) :
    Supports (residual e.dst) (Q*W.C) (W.single ω e p R a (F e.src)) := by
  rw [single_form,selectVec]
  split
  next h =>
    rw [e.divide,← h]
    exact ((((hf _ _).push (W.mem_use ha).1).mono
      (Nat.mul_le_mul_left _ ((W.mem_use ha).2.1.le.trans (W.mem_use ha).2.2.1))).restrict _).smul _
  next => simp only [map_zero,smul_zero]; exact supports_zero _ _ _

theorem advance_support (hf : confined Q F) :
    confined (Q*W.C) (W.advance ω p F) := by
  intro r R
  refine supports_sum _ _ fun e he => ?_
  rw [← (mem_filter.mp he).2, move_eq]
  exact supports_sum _ _ fun _ ha => W.single_support ω e p hf R _ ha

theorem frame_support (hf : ∀ r, Supports (residual r) Q (f r)) (j : ℕ) :
    confined (Q*W.C^j) (W.frame ω f j) := by
  induction j with
  | zero => rw [pow_zero,mul_one]; exact fun r R => (hf _).smul _
  | succ j ih => rw [frame,pow_succ,← mul_assoc]; exact W.advance_support ω whole ih

theorem advance_out (F : States n B) (r : Div n) (hr : W.C < R) :
    W.advance ω p F r R = 0 := by
  simp [advance,move,ready,not_le.mpr hr]

theorem frame_out (f : Div n → Space B) (j : ℕ) (r : Div n) (hr : W.C < R) :
    W.frame ω f j r R = 0 := by
  cases j with
  | zero => simp [frame,init,not_le.mpr hr]
  | succ j => exact W.advance_out ω whole _ _ hr

theorem frame_peak (f : Div n → Space B) (j : ℕ) (r : Div n) (R : ℕ) :
    ‖W.frame ω f j r R‖ ≤ peak W.C (W.frame ω f j r) := by
  rcases le_or_gt R W.C with h|h
  · exact peak_bound _ h
  rw [W.frame_out _ _ _ _ h,norm_zero]
  exact peak_pos ..

theorem advance_peak (F : States n B) (r : Div n) (R : ℕ) :
    ‖W.advance ω p F r R‖ ≤ peak W.C (W.advance ω p F r) := by
  rcases le_or_gt R W.C with h|h
  · exact peak_bound _ h
  rw [W.advance_out _ _ _ _ h,norm_zero]
  exact peak_pos ..

end Window


end

end Paper
end PierceResidues
