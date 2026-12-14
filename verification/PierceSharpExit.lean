module

public import PierceSharpLayer

/-!
# Leaving the low conductors with the full error bound of (4.9)
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {f : Div n → Space B} {ε : ℝ}

def leaveCost (N : ℕ) (T : ℝ) := profileSize T * (harmonic N * (harmonic N * 3))

theorem leaveCost_pos (N : ℕ) (T : ℝ) : 0 ≤ leaveCost N T :=
  mul_nonneg (profileSize_nonneg T) (by unfold harmonic; positivity)

theorem leaveCost_bound (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, 0 < N → log N ≤ T^50 → leaveCost N T ≤ poly T (4.5+ε) := by
  have hp : 0 < ε/4 := by positivity
  filter_upwards [harmonic_uniform hp,profileSize_bound hp,poly_constant hp 3]
    with T h1 h2 h3 N hn hl
  have hh := h1 N hn hl
  have ha := (harmonic_one_le hn).trans' zero_le_one
  have hb := (poly_pos T (ε/4)).le
  refine (mul_le_mul h2 (mul_le_mul hh (mul_le_mul hh h3 (by norm_num) hb)
    (by positivity) hb) (by positivity) (poly_pos ..).le).trans ?_
  rw [poly_mul,poly_mul,poly_mul]
  exact le_of_eq (by congr 1; ring)

namespace Window

variable (W : Window ξ T) (ω : Weight N) (p q : Mode)

theorem split_low (s : OrderScale N ξ T) (hd : n ∣ N) (hs : 3/4 ≤ σ)
    (hm : ∀ r, speed σ (f r)) (hi : 2 ≤ j) (hj : (j:ℝ) ≤ T^20) :
    ∃ U V : States n B, low T (W.frame ω f j) = U+V ∧
      Layer (0.05*T) (profile 0) U (3*σ^j*entrySize j f) ∧
      (∀ r R, bounded (0.05*T) (V r R)) ∧
      budget W.C V ≤ growth T (-0.0025*ξ) * (σ^j * volume f) := by
  let u := fun r => coordinateMax (f r)
  have hu : ∀ r, 0 ≤ u r := fun _ => coordinateMax_nonneg _
  let m := drift ξ T (fun t => ‖f t‖) j
  let b := drift ξ T u j
  have hm' : ∀ r, 0 ≤ m r := drift_pos ξ T (fun r => norm_nonneg (f r)) j
  have hb : ∀ r, 0 ≤ b r := drift_pos ξ T hu j
  have hp : 0 ≤ σ := by linarith
  have hsum : (∑ r, seedSize j (m r) (b r)) ≤ entrySize j f := by
    rw [← seedSize_sum,entrySize,seedSize,seedSize]
    split
    · exact drift_sum ξ T (fun r => norm_nonneg (f r)) j
    · exact drift_sum ξ T hu j
  choose U V he hU hV hw hv using fun r R =>
    (W.frame_low ω s.toSieveScale s.ready hd hs hm hu (fun r => coordinateMax_cap _) hj r R).split_bottom
      s.toScale hp (hm' _) (hb _) hi hj
  refine ⟨U,V,funext fun r => funext (he r),
    ⟨hU,fun r => 3*σ^j * seedSize j (m r) (b r),?_,?_,hw⟩,hV,?_⟩
  · intro r
    have := hm' r
    have := hb r
    unfold seedSize
    split <;> positivity
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  · refine (budget_bound hv).trans ?_
    rw [← mul_sum,← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (drift_sum ξ T (fun r => norm_nonneg (f r)) j) (by positivity)) (growth_pos ..).le

def leaveBound (N : ℕ) (ξ T σ : ℝ) (j : ℕ) (f : Div n → Space B) :=
  σ^j * (leaveCost N T * entrySize j f + growth T (-0.002*ξ) * volume f)

/-- Equation (4.9), with an explicit subpolynomial factor (leaveCost_bound).
The modes allow either sign at each of the one or two additional steps. -/
theorem leave_low (s : OrderScale N ξ T) (hd : n ∣ N) (hs : 3/4 ≤ σ)
    (hm : ∀ r, speed σ (f r)) (hi : 2 ≤ j) (hj : (j:ℝ) ≤ T^20) :
    budget W.C (W.advance ω p (low T (W.frame ω f j))) ≤ leaveBound N ξ T σ j f ∧
    budget W.C (W.advance ω q (W.advance ω p (low T (W.frame ω f j)))) ≤
      leaveBound N ξ T σ j f := by
  obtain ⟨U,V,he,hu,hv,hb⟩ := W.split_low ω s hd hs hm hi hj
  have ht := s.time
  have hp : 0 ≤ σ := by linarith
  have hz := entrySize_pos j f
  have hn := harmonic_one_le s.number
  have hg := growth_one ht.le (show 0 ≤ 2*rho ξ by have := s.rho_pos; positivity)
  have h1 := W.advance_profile ω p hd s.number hu
  have h2 := W.advance_profile ω q hd s.number h1
  have h3 := W.advance_tight ω p s.toScale (fun r R => (hv r R).mono (by linarith))
  have h4 := W.advance_tight ω q s.toScale (fun r R =>
    (W.advance_size ω p hv r R).mono (by linarith))
  have hd' : growth T (2*rho ξ) * (growth T (2*rho ξ) *
      (growth T (-0.0025*ξ) * (σ^j * volume f))) ≤ growth T (-0.002*ξ) * (σ^j*volume f) := by
    rw [← mul_assoc,← mul_assoc,growth_mul,growth_mul]
    exact mul_le_mul_of_nonneg_right ((growth_le s.time).mpr (by linarith [s.rho_le,s.pos]))
      (mul_nonneg (by positivity) (volume_pos _))
  have h5 := (h4.trans (mul_le_mul_of_nonneg_left (h3.trans
    (mul_le_mul_of_nonneg_left hb (growth_pos ..).le)) (growth_pos ..).le)).trans hd'
  have h6 := h3.trans ((le_mul_of_one_le_left (mul_nonneg (growth_pos ..).le (budget_pos ..))
    hg).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (growth_pos ..).le)
      (growth_pos ..).le).trans hd'))
  have h7 : profileSize T * (harmonic N * (harmonic N * (3*σ^j * entrySize j f))) +
      growth T (-0.002*ξ) * (σ^j*volume f) = leaveBound N ξ T σ j f := by
    unfold leaveBound leaveCost
    ring
  rw [he,advance_add,advance_add,← h7]
  constructor
  · refine (budget_add ..).trans (add_le_add ((h1.sharp_norm (T := T) (by linarith)
      (by decide) W.C).trans ?_) h6)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hn)
      (profileSize_nonneg _)
  · exact (budget_add ..).trans (add_le_add (h2.sharp_norm (T := T)
      (by linarith) (by decide) W.C) h5)

end Window

end

end Paper
end PierceResidues
