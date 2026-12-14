module

public import PierceFrame

/-!
# Probability bounds through all ordered low steps
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B j X : ℕ} {ξ T σ M b : ℝ}

def volume (f : Div n → Space B) := ∑ r, ‖f r‖

def drift (ξ T : ℝ) (u : Div n → ℝ) : ℕ → Div n → ℝ
  | 0 => u
  | j+1 => flow ξ T (drift ξ T u j)

theorem drift_pos (ξ T : ℝ) {u : Div n → ℝ} (hu : ∀ r, 0 ≤ u r) (j : ℕ) :
    ∀ r, 0 ≤ drift ξ T u j r := by
  induction j with
  | zero => exact hu
  | succ j ih => exact flow_nonneg _ _ ih

theorem drift_sum (ξ T : ℝ) {u : Div n → ℝ} (hu : ∀ r, 0 ≤ u r) (j : ℕ) :
    ∑ r, drift ξ T u j r ≤ ∑ r, u r := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (flow_total ξ T (drift_pos ξ T hu j)).trans ih

namespace Window

variable (W : Window ξ T) (ω : Weight N)

theorem frame_low (s : SieveScale N ξ T) (hr : MomentReady T) (hd : n ∣ N)
    {f : Div n → Space B} {u : Div n → ℝ} (hs : 3/4 ≤ σ)
    (hm : ∀ r, speed σ (f r)) (hu : ∀ r, 0 ≤ u r) (hc : ∀ r, capRow (f r) (u r))
    (hj : (j:ℝ) ≤ T^20) :
    ∀ r R, LowFit ξ T σ j (bottom B T (W.frame ω f j r R))
      (drift ξ T (fun r => ‖f r‖) j r) (drift ξ T u j r) := by
  induction j with
  | zero =>
    intro r R
    have h : Blend {()} (fun _ => W.init R) := ⟨by simpa using W.init_bound R⟩
    have he := LowFit.average h (by linarith) (norm_nonneg _) (hu r)
      (fun _ _ => LowFit.start s.toScale hr (f r) (hu r) hs (hm r) (hc r))
    simpa only [frame,map_smul,sum_singleton,drift] using he
  | succ j ih =>
    have he : (j:ℝ) ≤ T^20 := le_trans (Nat.cast_le.mpr (Nat.le_succ _)) hj
    intro r R
    simp only [frame,advance,drift,flow,Fourier.charge,map_sum]
    refine LowFit.sum fun e _ => ?_
    exact W.move_low ω e s hr hd hs (drift_pos ξ T (fun r => norm_nonneg (f r)) j _)
      (drift_pos ξ T hu j _) he (ih he _) (W.frame_speed ω hm j _) R

end Window

theorem envelope.bottom {w : ℕ → ℝ} {f : Space B} (h : envelope w f M)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 ≤ M) (T : ℝ) : envelope w (bottom B T f) M := by
  intro d hd v
  by_cases hb : d ≤ B
  · rw [row_bottom _ _ hd hb]
    split
    · rw [Pi.zero_apply,norm_zero]
      exact mul_nonneg (div_nonneg (hw _) (by positivity)) hm
    · exact h _ hd _
  · rw [row_out _ (fun h => hb (mem_Icc.mp h).2),Pi.zero_apply,norm_zero]
    exact mul_nonneg (div_nonneg (hw _) (by positivity)) hm

theorem LowFit.split_bottom {f : Space B} (h : LowFit ξ T σ j (bottom B T f) M b)
    (s : Scale ξ T) (hs : 0 ≤ σ) (hm : 0 ≤ M) (hb : 0 ≤ b)
    (hi : 2 ≤ j) (hj : (j:ℝ) ≤ T^20) :
    ∃ u v, bottom B T f = u + v ∧ bounded (0.05*T) u ∧ bounded (0.05*T) v ∧
      envelope (profile 0) u (3*σ^j * seedSize j M b) ∧
      ‖v‖ ≤ growth T (-0.0025*ξ) * (σ^j * M) := by
  obtain ⟨u,v,he,hu,hv⟩ := h
  refine ⟨bottom B T u,bottom B T v,?_,bottom_bounded T u,bottom_bounded T v,
    (hu.sharp hi).bottom (profile_nonneg _) (by unfold seedSize; split <;> positivity) T,
    (bottom_norm ..).trans (hv.now s hs hj hm)⟩
  rw [← map_add,← he,bottom_fixed]


end

end Paper
end PierceResidues
