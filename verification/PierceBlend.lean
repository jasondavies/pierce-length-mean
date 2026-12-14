module

public import PierceSelected

/-!
# Recombining the two last bins before squaring
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B j X : ℕ} {ξ T σ M b : ℝ}

variable {C Q : ℕ}

theorem gather {ι : Type*} [Fintype ι] (d : ι → Div n)
    (f : ι → Space B) (c : Div n → ℝ) :
    (∑ r, c r • (∑ i with d i = r, f i)) = ∑ i, c (d i) • f i := by
  simp only [sum_filter,smul_sum,smul_ite,smul_zero]
  rw [sum_comm]
  simp

namespace Window

variable (W : Window ξ T) (ω : Weight N) (e : Edge n ξ T) (p : Mode)

theorem single_form (a R : ℕ) (f : ℕ → Space B) :
    W.single ω e p R a f =
      (W.pulse R a * ω a) • restrictMap B (p a)
        (push B e.den a (selectVec e a (f (W.start a)))) := by
  apply space_ext
  intro d hd hb v
  rw [single,row_transport _ _ _ hd hb,row_smul,row_restrict _ _ hd hb]
  by_cases h : stepFactor a e.src = e.h
  · rw [selectVec,ite_eq_left h]
    change e.den.gcd a = e.h at h
    by_cases hp : p a d
    · rw [ite_eq_left hp,push,row_transport _ _ _ hd hb,
        scalar,Edge.part,ite_eq_left hp,slotFactor,ite_eq_left h]
      ring
    simp [scalar,Edge.part,hp]
  · rw [selectVec,ite_eq_right h,map_zero]
    change e.den.gcd a ≠ e.h at h
    simp [scalar,Edge.part,slotFactor,h,show row (0:Space B) d = 0 by
      funext; apply row_zero]

theorem single_sum {ι : Type*} (S : Finset ι) (f : ι → ℕ → Space B) (R a : ℕ) :
    W.single ω e p R a (fun r => ∑ i ∈ S, f i r) = ∑ i ∈ S, W.single ω e p R a (f i) := by
  simp only [single,map_sum]

theorem blend_at (F : States n B) (R : ℕ) (c : Div n → ℝ) (a : Fin W.C) :
    Fourier.blend (W.vectorAt ω F R) (fun i => ↑(c i.dst)) a =
      ∑ e : Edge n ξ T, c e.dst • W.single ω e W.plus R a (W.advance ω W.plus F e.src) := by
  simp only [Fourier.blend,real_to_complex,vectorAt,lastDigit,Steps.dst]
  unfold sent Steps.src
  rw [steps_sum (fun e t => c e.dst • W.single ω e W.plus R a
    (fun r => W.move ω t W.plus r (F t.src)))]
  refine sum_congr rfl fun e _ => ?_
  rw [← smul_sum,← W.single_sum ω e W.plus (arrives ξ T e.src)
    (fun t r => W.move ω t W.plus r (F t.src)) R a]
  rfl

theorem blend_total (F : States n B) (R : ℕ) (c : Div n → ℝ) :
    ∑ a, Fourier.blend (W.vectorAt ω F R) (fun i => ↑(c i.dst)) a =
      dotState (W.advance ω W.plus (W.advance ω W.plus F)) R c := by
  simp only [W.blend_at]
  rw [sum_comm]
  refine Eq.trans ?_ (gather Edge.dst
    (fun e : Edge n ξ T => W.move ω e W.plus R (W.advance ω W.plus F e.src)) c).symm
  exact sum_congr rfl fun e _ => by rw [← smul_sum,← move_sum]

theorem blend_form (F : States n B) (R : ℕ) (c : Div n → ℝ) (a : Fin W.C) :
    Fourier.blend (W.vectorAt ω F R) (fun i => ↑(c i.dst)) a =
    (W.pulse R a * ω a) • restrictMap B (W.plus a)
      (∑ e : Edge n ξ T, push B e.den a
        (transportedTest (W.advance ω W.plus F) W.start c a e)) := by
  rw [blend_at,map_sum,smul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [single_form,smul_comm,transportedTest,selectVec,selectVec]
  split
  · simp only [← real_to_complex,map_smul]
  · simp

end Window


end

end Paper
end PierceResidues
