module

public import PierceEqual

/-!
# Accounting for omitted vectors in the equal-digit term
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B j X : ℕ} {ξ T σ M b : ℝ}

variable {Q C : ℕ}

def subtractVec (F : States n B) (Y : ℕ → ℕ) (e : Edge n ξ T) (a : Fin C) :=
  selectVec e a (F e.src (Y a))

theorem subtractVec_zero (F : States n B) (Y : ℕ → ℕ) (e : Edge n ξ T)
    (a : Fin C) (h : ¬e.h ∣ a.val) : subtractVec F Y e a = 0 := by
  rw [subtractVec,selectVec,ite_eq_right]
  exact fun he => h (he ▸ Nat.gcd_dvd_right e.den a.val)

theorem subtractVec_eq (F : States n B) (Y : ℕ → ℕ) (c : Div n → ℝ) :
    weightedState (C := C) F ξ T Y c =
      fun q : Fin C × Fin n => ∑ e : Edge n ξ T,
        mult e.h q.2 • c e.dst • subtractVec F Y e q.1 := by
  funext q
  rw [weightedState_eq]
  refine sum_congr rfl fun e _ => ?_
  rw [real_to_complex,transportedTest,subtractVec,selectVec,selectVec]
  split <;> simp

namespace Window

variable (W : Window ξ T) (ω : Weight N) (F : States n B)

def gap := W.advance ω whole (W.advance ω whole F) - W.advance ω W.plus (W.advance ω W.plus F)
def peakGap (r : Div n) := peak W.C (W.gap ω F r)
def missed (e : Edge n ξ T) := peak W.C (W.advance ω W.minus F e.src)

theorem gap_eq : W.gap ω F =
    W.advance ω W.minus (W.advance ω whole F) + W.advance ω W.plus (W.advance ω W.minus F) := by
  unfold gap
  rw [W.split_signs ω (W.advance ω whole F), W.split_signs ω F,advance_add]
  abel

theorem missed_bound (e : Edge n ξ T) (a : Fin W.C) :
    ‖subtractVec (W.advance ω W.minus F) W.start e a‖ ≤ W.missed ω F e := by
  unfold subtractVec selectVec
  split
  · exact W.advance_peak ..
  · rw [norm_zero]; exact peak_pos ..

theorem gap_bound (R : ℕ) (c : Div n → ℝ) :
    ‖dotState (W.advance ω whole (W.advance ω whole F)) R c -
      ∑ a, Fourier.blend (W.vectorAt ω F R) (fun i => ↑(c i.dst)) a‖ ≤
        ∑ r, |c r| * W.peakGap ω F r := by
  rw [blend_total,← dotState_sub]
  by_cases h : R ≤ W.C
  · exact dotState_bound _ _ h
  rw [dotState]
  simp only [Pi.sub_apply,W.advance_out _ _ _ _ (not_le.mp h),sub_zero,smul_zero,sum_const_zero,
    norm_zero]
  exact sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (peak_pos ..)

theorem corrected (c : Div n → ℝ) :
    (weightedState (C := W.C) (W.advance ω whole F) ξ T W.start c -
      fun q : Fin W.C × Fin n => ∑ e : Edge n ξ T, mult e.h q.2 •
        c e.dst • subtractVec (W.advance ω W.minus F) W.start e q.1) =
    weightedState (W.advance ω W.plus F) ξ T W.start c := by
  rw [← subtractVec_eq,split_signs]
  funext q
  simp only [Pi.sub_apply,weightedState,dotState,Pi.add_apply,smul_add,sum_add_distrib,
    add_sub_cancel_right]

def fee (r : Div n) :=
  W.peakGap ω F r + Fourier.charge Edge.dst (fun e => W.missed ω F e/e.h) r +
    Fourier.charge Steps.dst (W.penalty F) r

theorem fee_nonneg (r : Div n) : 0 ≤ W.fee ω F r :=
  add_nonneg (add_nonneg (peak_pos ..)
    (sum_nonneg fun _ _ => div_nonneg (peak_pos ..) (Nat.cast_nonneg _)))
    (sum_nonneg fun _ _ => W.penalty_pos ..)

theorem fee_eq : ∑ r, W.fee ω F r = budget W.C (W.gap ω F) +
    (∑ e : Edge n ξ T, W.missed ω F e/e.h) + ∑ i, W.penalty F i := by
  simp only [fee,sum_add_distrib,Fourier.charge_total]
  rfl

theorem recurrence (hn : 0 < n) (s : Scale ξ T) (hb : log B ≤ T^50)
    (hf : confined Q (W.advance ω W.plus F)) (ht : Q*W.C ≤ B)
    (R : ℕ) (c : Div n → ℝ) :
    ‖dotState (W.advance ω whole (W.advance ω whole F)) R c‖ ≤
      (∑ r, W.fee ω F r * |c r|) +
      Fourier.diagNorm (C := W.C) W.start R
        (weightedState (W.advance ω whole F) ξ T W.start c) := by
  refine Fourier.single_step hn W.start (fun i _ => W.start_le i) R c _
    (weightedState (W.advance ω whole F) ξ T W.start c)
    (W.vectorAt ω F R) Steps.dst (W.penalty F)
    (subtractVec (W.advance ω W.minus F) W.start) Edge.dst Edge.h (W.peakGap ω F)
    (W.missed ω F) Edge.factor (fun _ => peak_pos ..) (subtractVec_zero _ _)
    (W.missed_bound ω F) (W.penalty_pos _) (W.different ω F s hb R)
    ?_ (W.gap_bound ω F R c)
  rw [W.corrected]
  exact W.equal_total ω hn hf ht R c

end Window


end

end Paper
end PierceResidues
