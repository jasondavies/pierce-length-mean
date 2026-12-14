module

public import PierceWeightedAtoms

/-!
# The weighted assertion at the start of Section 6 on every large subgrid
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {m : ℕ} {c : ℝ}

theorem direct_subgrid (hm : 0 < m) (he : 0.99*log N ≤ log m) (hx : cutoffRange N X)
    (hle : 17 * log (X:ℝ)^2 ≤ log N) (hr : c ≤ 1/10) (D : ℕ) :
    weightedAt N m m D X (60*exp (-c*(log N/log X))) ∧
    terminated m X (full m) ≤ 60*exp (-c*(log N/log X)) := by
  have hp : 0 < log X := by linarith [cutoff_log hx.1]
  have hl := log_natCast_nonneg N
  have h : 16*log (X:ℝ)^2 ≤ log m := by nlinarith
  have e : directCost (log m) (log X) ≤ 60*exp (-c*(log N/log X)) := by
    refine mul_le_mul (by norm_num) (exp_le_exp.mpr ?_) (exp_pos _).le (by norm_num)
    have h0 := mul_le_mul_of_nonneg_right hr hl
    field_simp
    linarith
  exact ⟨fun ω f U hU hf => (small_weighted hm hx.1 h ω f U hU hf).trans
    (mul_le_mul_of_nonneg_left e hU),(direct_termination hm hx.1 h).trans e⟩

/-- Both assertions for every M dividing N with M ≥ N^0.99, with the
sum of absolute differences for the two complex measures. -/
theorem weighted_comparison :
    ∃ D : ℕ, 2 ≤ D ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ X,
    cutoffRange N X → ∀ m : ℕ, m ∣ N → 0.99 * log N ≤ log m →
      let E := 60 * exp (-c*(log N/log X))
      (∀ ω : Weight N, weightedGap ω m D m X ≤ E) ∧ terminated m X (full m) ≤ E := by
  obtain ⟨D,hD,c,hc,hu,h⟩ := local_of_initial initial_estimate
  refine ⟨D,hD,finalRate c,finalRate_pos hc,?_⟩
  filter_upwards [h,room_eventually hD,eventually_gt_atTop 0,sqrt_log_large (2/c)]
    with N h1 h2 hn hs X hr m hm he
  have hp := Nat.pos_of_dvd_of_pos hm hn
  rcases le_or_gt (17*log (X:ℝ)^2) (log N) with le|gt
  · obtain ⟨hg,ht⟩ := direct_subgrid hp he hr le
      (show finalRate c ≤ 1/10 by unfold finalRate; exact (min_le_right ..).trans (by norm_num)) D
    exact ⟨fun ω => hg.sum_bound ω,ht⟩
  obtain ⟨s⟩ := schedule_exists (h2 X hr gt) hr.1
  rw [div_mul_eq_mul_div,div_le_iff₀ hc] at hs
  have hi := s.interior hn hr hc hu (by linarith) hm he h1.1 h1.2
  have hx : 1 ≤ X := by linarith [hr.1]
  have hg := hi.restore hp hx
  rw [← mul_assoc,show (2:ℝ)*30 = 60 by norm_num] at hg
  exact ⟨fun ω => hg.sum_bound ω,(hi.terminate hp hx).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le)⟩

end

end Paper
end PierceResidues
