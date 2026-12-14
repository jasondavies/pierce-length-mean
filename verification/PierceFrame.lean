module

public import PierceMove

/-!
# Ordered digit products and their low rows
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B j X : ℕ} {ξ T σ M b : ℝ}

namespace Window

variable (W : Window ξ T) (ω : Weight N) (e : Edge n ξ T) (p : Mode)

def init (R : ℕ) : ℂ := if W.A ≤ R ∧ R ≤ W.C then (W.A:ℂ) / R else 0

theorem init_bound (R : ℕ) : ‖W.init R‖ ≤ 1 := by
  unfold init
  split
  next hr =>
    have := W.pos.trans_le hr.1
    rw [norm_div,Complex.norm_natCast,Complex.norm_natCast,div_le_one (by positivity)]
    exact Nat.cast_le.mpr hr.1
  next => simp

def frame (f : Div n → Space B) : ℕ → States n B
  | 0 => fun r R => W.init R • f r
  | j+1 => W.advance ω whole (frame f j)

theorem move_add (R : ℕ) (F G : ℕ → Space B) :
    W.move ω e p R (fun r => F r + G r) = W.move ω e p R F + W.move ω e p R G := by
  simp only [move,map_add,smul_add,sum_add_distrib]

theorem move_mass {F : ℕ → Space B} (hm : ∀ R, noMass (F R)) (R : ℕ) :
    noMass (W.move ω e p R F) :=
  noMass_sum _ fun J _ => ((hm _).packet J.packet _).smul _

theorem frame_speed {f : Div n → Space B} (hm : ∀ r, speed σ (f r)) (j : ℕ) :
    ∀ r R, speed σ (W.frame ω f j r R) := by
  by_cases h : σ = 1
  · exact fun _ _ => Or.inl h
  induction j with
  | zero => exact fun r R => (hm r).smul _
  | succ j ih =>
    exact fun r R => Or.inr (noMass_sum _ fun e _ =>
      W.move_mass ω e whole (fun i => (ih _ i).resolve_left h) R)

theorem move_bottom (R : ℕ) (F : ℕ → Space B) :
    bottom B T (W.move ω e p R F) =
    bottom B T (W.move ω e p R (fun r => bottom B T (F r))) := by
  simp only [move_eq,map_sum]
  refine sum_congr rfl fun a _ => ?_
  apply space_ext
  intro d hd hb v
  rw [row_bottom _ _ hd hb,row_bottom _ _ hd hb]
  by_cases hh : high T d
  · simp only [ite_eq_left hh]
  have hl : ¬high T (source a d) := fun h =>
    hh (lt_of_lt_of_le h (log_dvd hd (source_dvd ..)))
  rw [ite_eq_right hh,ite_eq_right hh,single,single,
    row_transport _ _ _ hd hb,row_transport _ _ _ hd hb,
    row_bottom _ _ (source_pos a hd) ((source_le ..).trans hb),ite_eq_right hl]

theorem move_low (s : SieveScale N ξ T) (hr : MomentReady T) (hd : n ∣ N)
    (hs : 3/4 ≤ σ) (hm : 0 ≤ M) (hb : 0 ≤ b) (hj : (j:ℝ) ≤ T^20)
    {F : ℕ → Space B} (hF : ∀ R, LowFit ξ T σ j (bottom B T (F R)) M b)
    (hf : ∀ R, speed σ (F R)) (R : ℕ) :
    LowFit ξ T σ (j+1) (bottom B T (W.move ω e whole R F)) (e.prob*M) (e.prob*b) := by
  rw [W.move_bottom]
  simp only [move,map_sum,map_smul]
  refine LowFit.average (W.blend _) (by linarith) (mul_nonneg e.prob_nonneg hm)
    (mul_nonneg e.prob_nonneg hb) fun J hj' => ?_
  have he : e.part ω whole = fun a d => slotFactor ω e.den e.h d a := by
    funext a d
    exact ite_eq_left trivial
  rw [he]
  exact J.step_low s hr ω (residual_pos _) ((residual_dvd e.src).trans hd) e.dvd e.cap
    (W.inside _ (mem_filter.mp hj').1).2 hs hm hj (hF _)
    ((hf _).imp_right fun h => h.restrict _)

end Window


end

end Paper
end PierceResidues
