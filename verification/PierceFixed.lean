module

public import PierceBudget

/-!
# Excluding large individual denominator gains

The event is tested at N and is independent of the entering denominator.
The bound holds at every scale T at least exp(0.04 log log N).
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter

noncomputable section

variable {N X : ℕ} {ρ T c b : ℝ}

theorem log_slow (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, log x ≤ c * x := by
  filter_upwards [eventually_ge_atTop 1, Real.isLittleO_log_id_atTop.def hc] with x hx h
  simpa only [Real.norm_eq_abs, id, abs_of_nonneg (Real.log_nonneg hx),
    abs_of_pos (by linarith : 0 < x)] using h

theorem slow_constant (hc : 0 < c) (b : ℝ) :
    ∀ᶠ x : ℝ in atTop, b ≤ c * x := by
  filter_upwards [eventually_ge_atTop (b/c)] with x h
  rw [mul_comm]
  exact (div_le_iff₀ hc).mp h

theorem exp_absorb (hc : 0 < c) (b : ℝ) :
    ∀ᶠ x : ℝ in atTop, b*x ≤ exp (c*x) := by
  by_cases hb : 0 < b
  · filter_upwards [eventually_gt_atTop 0, log_slow (half_pos hc),
      slow_constant (half_pos hc) (log b)] with x hx hl hk
    rw [← Real.log_le_iff_le_exp (by positivity), log_mul hb.ne' hx.ne']
    linarith
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hb) hx.le).trans (exp_pos _).le

theorem scale_top (hc : 0 < c) :
    Tendsto (fun N : ℕ => exp (c * log (log N))) atTop atTop :=
  tendsto_exp_atTop.comp (loglogN_top.const_mul_atTop hc)

theorem fixed_growth (hc : 0 < c) : ∀ᶠ N : ℕ in atTop,
    ∀ T, exp (0.04 * log (log N)) ≤ T →
      log (1+T) + (2 + 2 * 0.001 * gcdRate N 0.001) ≤ c*T := by
  have lim := scale_top (by norm_num : (0:ℝ) < 0.04)
  have lim' := scale_top (by norm_num : (0:ℝ) < 0.02)
  have logb : ∀ᶠ T : ℝ in atTop, 1 ≤ T ∧ log (1+T) ≤ c/3*T ∧ 3 ≤ c/3*T := by
    filter_upwards [eventually_ge_atTop 1, log_slow (show 0 < c/6 by positivity),
      slow_constant (show 0 < c/6 by positivity) (log 2), slow_constant (show 0 < c/3 by positivity) 3]
      with T ht hl hb hk
    refine ⟨ht, (log_le_log (by positivity) (by linarith : 1+T ≤ 2*T)).trans ?_, hk⟩
    rw [log_mul (by norm_num) (by positivity)]
    linarith
  obtain ⟨y,hy⟩ := eventually_atTop.1 logb
  filter_upwards [logN_top.eventually (eventually_ge_atTop 1),
    loglogN_top.eventually (eventually_ge_atTop 1), lim.eventually (eventually_ge_atTop y),
    lim'.eventually (eventually_ge_atTop (3/c)),
    loglogN_top.eventually (exp_absorb (by norm_num : (0:ℝ) < 0.0185) 3)]
    with N hl hs hy' hm h T ht
  let S := log (log N)
  obtain ⟨pt,bl,b3⟩ := hy T (hy'.trans ht)
  have a : gcdRate N 0.001 ≤ exp (0.02*S) + 1 := by
    refine (rate_bound hl (by norm_num) (by norm_num)).trans (add_le_add_left ?_ _)
    have e : 2*S + 1 ≤ exp (0.0185*S) := le_trans (by change 1 ≤ S at hs; linarith) h
    refine (mul_le_mul_of_nonneg_left e (exp_pos _).le).trans ?_
    rw [← exp_add]
    unfold S
    exact exp_le_exp.mpr (by linarith)
  have b : exp (0.02*S) ≤ c/3*T := by
    have e : (3/c) * exp (0.02*S) ≤ T := by
      refine (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans ?_
      rw [← exp_add]
      exact le_trans (exp_le_exp.mpr (by unfold S; linarith)) ht
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at e
    linarith
  linarith [exp_pos (0.02*S)]


theorem gcdRate_nonneg (N : ℕ) (t : ℝ) : 0 ≤ gcdRate N t :=
  sum_nonneg fun d _ => mul_nonneg (mangoldt_nonneg d) (by positivity)

theorem fixed_budget (hp : 0 < ρ) : ∀ᶠ N : ℕ in atTop,
    ∀ T, exp (0.04 * log (log N)) ≤ T →
    ∀ s ⊆ Icc 1 ⌊exp T⌋₊,
    ∑ a ∈ s with ρ*T < log (Nat.gcd N a : ℝ), 1/(a:ℝ) ≤ exp (-0.0005*ρ*T) := by
  filter_upwards [fixed_growth (show 0 < 0.0005*ρ by positivity),
    eventually_gt_atTop 0] with N h hn T ht s hs
  have pt := (exp_pos _).trans_le ht
  have hx := (Nat.one_le_floor_iff _).mpr (one_le_exp_iff.mpr pt.le)
  have lx : log (⌊exp T⌋₊:ℝ) ≤ T :=
    (log_le_iff_le_exp (by positivity)).mpr (Nat.floor_le (exp_pos _).le)
  have r := tilt_general hn hx (show 0 ≤ (0.001:ℝ) by norm_num)
    le_rfl (gcdRate_nonneg N 0.001)
  have b : tilt N ⌊exp T⌋₊ 0.001 ≤ exp (0.0005*ρ*T) := by
    refine r.trans ((mul_le_mul_of_nonneg_right (add_le_add_right lx _) (exp_pos _).le).trans ?_)
    have e := exp_le_exp.mpr (h T ht)
    rw [exp_add, exp_log (by positivity)] at e
    exact e
  rw [show -0.0005*ρ*T = 0.0005*ρ*T - 0.001*(ρ*T) by ring,
    exp_sub, le_div_iff₀ (by positivity), sum_mul]
  refine le_trans ?_ b
  unfold tilt
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    ((filter_subset _ _).trans hs) (fun _ _ _ => by unfold gcdWeight; positivity))
  intro a ha
  rw [one_div, inv_mul_eq_div, gcdWeight]
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (mem_filter.mp ha).2.le (by norm_num))) (by positivity)

end

end Paper
end PierceResidues
