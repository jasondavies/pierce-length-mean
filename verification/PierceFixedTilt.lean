module

public import PierceFixed

/-!
# The fixed tilt used for the exceptional bins in Section 6.1
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

/-- The elementary bound on F(1/1000), before absorbing the power of log N
into the scale of the containing interval. -/
theorem tilt_fixed : ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, 1 ≤ X →
    tilt N X 0.001 ≤ (1 + log X) * exp (3 * (log N)^(0.002:ℝ)) := by
  filter_upwards [eventually_gt_atTop 0,logN_top.eventually (eventually_ge_atTop 1),
    loglogN_top.eventually (eventually_ge_atTop 1),
    loglogN_top.eventually (exp_absorb (by norm_num : (0:ℝ) < 0.0005) 3)]
    with N hn hl hs h X hx
  let S := log (log N)
  have e : 2*S+1 ≤ exp (0.0005*S) := le_trans (by change 1 ≤ S at hs; linarith) h
  have a : gcdRate N 0.001 ≤ exp (0.002*S) + 1 := by
    refine (rate_bound hl (by norm_num) (by norm_num)).trans (add_le_add_left ?_ _)
    refine (mul_le_mul_of_nonneg_left e (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact exp_le_exp.mpr (by unfold S; linarith)
  have b : 1 ≤ exp (0.002*S) := one_le_exp_iff.mpr (by change 1 ≤ S at hs; linarith)
  refine (tilt_general hn hx (by norm_num) le_rfl (gcdRate_nonneg ..)).trans ?_
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by linarith [log_natCast_nonneg X])
  rw [Real.rpow_def_of_pos (by linarith : 0 < log N),mul_comm (log (log N))]
  change 2 + 2 * 0.001 * gcdRate N 0.001 ≤ 3 * exp (0.002*S)
  linarith

end

end Paper
end PierceResidues
