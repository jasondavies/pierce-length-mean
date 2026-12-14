module

public import PierceGap

/-!
# A common bound for the general and centered initial states
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B j X : ℕ} {ξ T σ M b : ℝ}

variable {Z : ℝ} {o k : ℕ} {f : Div n → Space B}

/-- For a centered restart, the initial norm can exceed the bound Z
on the total coordinate majorant. Only the exponentially small defect
pays the larger norm, and iteration starts one step later. -/
structure Start (ξ T σ : ℝ) (o : ℕ) (f : Div n → Space B) (Z : ℝ) : Prop where
  rate : 3/4 ≤ σ
  max : σ ≤ 1
  mass : ∀ r, speed σ (f r)
  pos : 0 ≤ Z
  norm : growth T (-0.001*ξ)*volume f ≤ Z
  early : o = 0 → volume f ≤ Z
  coordinates : ∃ u : Div n → ℝ, (∀ r, 0 ≤ u r) ∧ (∑ r, u r) ≤ Z ∧ ∀ r, capRow (f r) (u r)

theorem volume_pos (f : Div n → Space B) : 0 ≤ volume f := sum_nonneg fun _ _ => norm_nonneg _

theorem Start.simple (s : Scale ξ T) (hs : 3/4 ≤ σ) (hm : σ ≤ 1)
    (hf : ∀ r, speed σ (f r)) : Start ξ T σ 0 f (volume f) := by
  have he : growth T (-0.001*ξ) ≤ 1 := by
    rw [← growth_zero T]
    exact (growth_le s.time).mpr (by linarith [s.pos])
  exact ⟨hs,hm,hf,volume_pos _,mul_le_of_le_one_left (volume_pos _) he,
    fun _ => le_rfl,fun r => ‖f r‖,fun _ => norm_nonneg _,le_rfl,fun _ => cap_norm _⟩

theorem Start.nonneg (h : Start ξ T σ o f Z) : 0 ≤ σ := by linarith [h.rate]

theorem Start.seed (h : Start ξ T σ o f Z) (ho : o+2 ≤ j)
    {u : Div n → ℝ} (hu : ∀ r, 0 ≤ u r) (hs : (∑ r, u r) ≤ Z) :
    (∑ r, seedSize j (drift ξ T (fun t => ‖f t‖) j r) (drift ξ T u j r)) ≤ Z := by
  rw [← seedSize_sum,seedSize]
  split
  next hj =>
    exact (drift_sum ξ T (fun r => norm_nonneg (f r)) j).trans (h.early (by omega))
  next => exact (drift_sum ξ T hu j).trans hs

namespace Window

variable (W : Window ξ T) (ω : Weight N)

theorem prepare (s : OrderScale N ξ T) (hd : n ∣ N) (h : Start ξ T σ o f Z)
    (ho : o+2 ≤ j) (hj : (j:ℝ) ≤ T^20) :
    ∃ U V : States n B, low T (W.frame ω f j) = U+V ∧
      Layer (0.05*T) (profile 0) U (3*σ^j*Z) ∧
      (∀ r R, bounded (0.05*T) (V r R)) ∧
      budget W.C V ≤ growth T (-0.0025*ξ) * (σ^j * volume f) := by
  obtain ⟨u,hu,hs,hc⟩ := h.coordinates
  let m := drift ξ T (fun r => ‖f r‖) j
  let b := drift ξ T u j
  have hm : ∀ r, 0 ≤ m r := drift_pos ξ T (fun r => norm_nonneg (f r)) j
  have hb : ∀ r, 0 ≤ b r := drift_pos ξ T hu j
  have hp := h.nonneg
  choose U V he hU hV hw hv using fun r R =>
    (W.frame_low ω s.toSieveScale s.ready hd h.rate h.mass hu hc hj r R).split_bottom
      s.toScale hp (hm _) (hb _) (by omega) hj
  refine ⟨U,V,funext fun r => funext (he r),
    ⟨hU,fun r => 3*σ^j * seedSize j (m r) (b r),?_,?_,hw⟩,hV,?_⟩
  · intro r
    have := hm r
    have := hb r
    unfold seedSize
    split <;> positivity
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.seed ho hu hs) (by positivity)
  · refine (budget_bound hv).trans ?_
    rw [← mul_sum,← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (drift_sum ξ T (fun r => norm_nonneg (f r)) j) (by positivity)) (growth_pos ..).le

end Window


end

end Paper
end PierceResidues
