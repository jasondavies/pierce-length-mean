module

public import PierceLayer

/-!
# Separating the two signs and the two conductor ranges
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B j X : ℕ} {ξ T σ M b : ℝ}

variable {F G : States n B}

def low (T : ℝ) (F : States n B) : States n B := fun r R => bottom B T (F r R)

namespace Window

variable (W : Window ξ T) (ω : Weight N) (e : Edge n ξ T) (p : Mode)

theorem advance_add (F G : States n B) :
    W.advance ω p (F+G) = W.advance ω p F + W.advance ω p G := by
  funext r R
  simp only [advance,move,Pi.add_apply,map_add,smul_add,sum_add_distrib]

theorem advance_neg (F : States n B) :
    W.advance ω p (-F) = -W.advance ω p F := by
  funext r R
  simp only [advance,move,Pi.neg_apply,map_neg,smul_neg,sum_neg_distrib]

theorem advance_sub (F G : States n B) :
    W.advance ω p (F-G) = W.advance ω p F - W.advance ω p G := by
  rw [sub_eq_add_neg,advance_add,advance_neg,sub_eq_add_neg]

theorem split_signs (F : States n B) :
    W.advance ω whole F = W.advance ω W.plus F + W.advance ω W.minus F := by
  funext r R
  simp only [advance,move_eq,Pi.add_apply,← sum_add_distrib]
  refine sum_congr rfl fun e _ => sum_congr rfl fun a _ => ?_
  apply space_ext
  intro d hd hb v
  simp only [single,row_add,row_transport _ _ _ hd hb,scalar,Edge.part,whole,minus]
  by_cases h : W.plus a d <;> simp [h]

theorem split_high (F : States n B) :
    W.advance ω W.minus F = W.advance ω W.afterHigh F + W.advance ω W.minus (low T F) := by
  funext r R
  simp only [advance,move_eq,Pi.add_apply,← sum_add_distrib]
  refine sum_congr rfl fun e _ => sum_congr rfl fun a _ => ?_
  apply space_ext
  intro d hd hb v
  simp only [single,row_add,row_transport _ _ _ hd hb,scalar,Edge.part,afterHigh,
    low,row_bottom _ _ (source_pos a hd) ((source_le ..).trans hb)]
  by_cases h : high T (source a d) <;> simp [h]

theorem frame_sub (f g : Div n → Space B) (j : ℕ) :
    W.frame ω (f-g) j = W.frame ω f j - W.frame ω g j := by
  induction j with
  | zero => funext r R; simp only [frame,Pi.sub_apply,smul_sub]
  | succ j ih => rw [frame,frame,frame,ih,advance_sub]

theorem frame_plus (f : Div n → Space B) (j : ℕ) :
    W.frame ω f (j+2) - W.advance ω W.plus (W.advance ω W.plus (W.frame ω f j)) =
      W.advance ω W.minus (W.frame ω f (j+1)) +
      W.advance ω W.plus (W.advance ω W.minus (W.frame ω f j)) := by
  rw [frame,split_signs,frame,split_signs,advance_add]
  abel

theorem prior (s : Scale ξ T) (hb : log B ≤ T^50) (F : ℕ → Space B) (R : ℕ) :
    Prior ξ T (W.move ω e W.plus R F) (peak W.C F) := by
  refine (W.blend _).prior fun J hj => J.packet.prior s hb
    (e.fits _ _ _) (J.packet.signs_plus s ?_) (peak_bound _ (W.below hj))
  intro a ha d hd he
  have hw := (e.selection ω W.plus a d (right_ne_zero_of_mul he)).1
  rw [plus,W.start_eq (mem_filter.mp hj).1 (mem_filter.mp ha).1] at hw
  exact hw

theorem following {J : Slot ξ T} (hj : J ∈ W.bins) :
    J.packet.following (J.weighted (e.part ω W.afterHigh)) := by
  apply J.packet.signs_minus
  intro a ha d _ he
  have hw := (e.selection ω W.afterHigh a d (right_ne_zero_of_mul he)).1
  rw [afterHigh,minus,plus,W.start_eq hj (mem_filter.mp ha).1] at hw
  exact hw

theorem high_pair (s : MomentScale ξ T) (hb : log B ≤ T^50) (f : Edge n ξ T)
    (F : ℕ → Space B) (R : ℕ) :
    ‖W.move ω e W.afterHigh R (fun r => W.move ω f whole r F)‖ ≤
      growth T (-0.000000025) * peak W.C F := by
  have hn := mul_nonneg (growth_pos T (-0.000000025)).le (peak_pos W.C F)
  refine (W.blend _).vector hn fun J hj => ?_
  simp only [move,map_sum,map_smul]
  refine (W.blend _).vector hn fun K hk => ?_
  exact (K.packet.minus_high J.packet s hb (f.fits ω whole K)
    (e.fits ω _ J) (W.following ω e (mem_filter.mp hj).1) _).trans
    (mul_le_mul_of_nonneg_left (peak_bound _ (W.below hk)) (growth_pos ..).le)

end Window


end

end Paper
end PierceResidues
