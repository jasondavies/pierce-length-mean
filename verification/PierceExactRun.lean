module

public import PierceLastWord

/-!
# Exact identification of the ordered sum with a weighted word law
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

def sliceAt (F : States n B) (R : ℕ) : Bundle n B := fun r => F r R

theorem restrict_all (f : Space B) (a : ℕ) : restrictMap B (whole a) f = f := by
  apply space_ext
  intro d hd hb x
  rw [row_restrict _ _ hd hb,ite_eq_left (show whole a d from trivial)]

theorem single_ship (f : Bundle n B) (ξ T : ℝ) (a : ℕ) :
    ship n B {a} (fun m => caps ξ T m {a}) f =
    ∑ e : Edge n ξ T, pin e.dst (push B e.den a (selectVec e a (f e.src))) := by
  let y := fun r t : Div n => pin t (push B (residual r) a (f r))
  refine Eq.trans ?_ ((selected_sum ξ T a y).symm.trans ?_)
  · rw [ship,LinearMap.coe_mk,AddHom.coe_mk]
    refine sum_congr rfl fun r _ => ?_
    simp only [caps_single,y,keepFactor,stepFactor,residual,landed,
      product,prod_singleton]
    have h : wordMap B (n/r.val) {a} (f r) = push B (n/r.val) a (f r) := by
      simp [wordMap,listed,sequenceMap]
    by_cases h1 : log ((n / r.val).gcd a) ≤ rho ξ*T <;> simp [h1,h]
  refine sum_congr rfl fun e _ => ?_
  rw [selectVec]
  split
  · rfl
  · rw [map_zero]; funext t; simp [pin]

namespace Window

variable (W : Window ξ T) (ω : Weight N)

theorem advance_value (F : States n B) (R : ℕ) :
    sliceAt (W.advance ω whole F) R =
      ∑ a ∈ W.useAt R, (W.pulse R a * ω a) •
        ship n B {a} (fun m => caps ξ T m {a}) (sliceAt F (W.start a)) := by
  funext t
  simp only [sliceAt,advance,move_eq,single_form,restrict_all,Finset.sum_apply,Pi.smul_apply,
    single_ship,smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e.dst = t <;> simp [pin,h]

theorem frame_value {q : ℕ → ℂ} (hq : W.tint q) (f : Bundle n B) (j : ℕ)
    (ha : W.A ≤ R) (hc : R ≤ W.C) :
    sliceAt (W.frame ω f j) R = batch n B q ω W.A R (W.chosen R j) f := by
  induction j generalizing R with
  | zero =>
    rw [W.chosen_sum,list_zero,sum_singleton,colour_empty,ship_empty]
    funext r
    simp only [sliceAt,frame,init,ite_eq_left (show W.A ≤ R ∧ R ≤ W.C from ⟨ha,hc⟩),Pi.smul_apply]
  | succ j ih =>
    rw [frame,W.advance_value,W.batch_step ω hq]
    refine sum_congr rfl fun a h => ?_
    rw [ih (W.use_sub h).1 ((W.start_le a).trans ((W.mem_use h).2.1.le.trans hc))]

theorem frame_end {q : ℕ → ℂ} (hq : W.tint q) (f : Bundle n B) (j : ℕ) :
    sliceAt (W.frame ω f j) W.C = batch n B q ω W.A W.C (W.chosen W.C j) f :=
  W.frame_value ω hq f j W.order le_rfl

theorem batch_size {q : ℕ → ℂ} (hq : W.tint q) (f : Bundle n B) (j : ℕ) :
    volume (batch n B q ω W.A W.C (W.chosen W.C j) f) ≤ W.sizeAt ω f j := by
  rw [← frame_end W ω hq f j]
  exact sum_le_sum fun _ _ => W.frame_peak ..

end Window


end

end Paper
end PierceResidues
