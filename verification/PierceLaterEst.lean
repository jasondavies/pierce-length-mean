module

public import PierceLater

/-!
# The later residue estimate with an absolute rate
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


theorem scale_floor : ∀ᶠ N : ℕ in atTop,
    exp (0.4 * log (log N)) ≤ 0.09 * √(log N) := by
  filter_upwards [logN_top.eventually (eventually_gt_atTop 0),
    loglogN_top.eventually (slow_constant (by norm_num : (0:ℝ) < 0.1) (-log 0.09))]
    with N h1 h2
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_mul (by norm_num)
    (by positivity),log_sqrt h1.le]
  linarith

theorem later_est (hx : Tiny ξ) (hd : Spacious D) :
    ∀ᶠ N : ℕ in atTop, laterEst N D (localRate ξ) := by
  filter_upwards [bin_eventually hx,scale_floor,eventually_gt_atTop 0,
    loglogN_top.eventually (eventually_ge_atTop (log D))] with N h1 h2 hn h3 i m n h
  intro T ht hr ha hw
  have h4 := log_natCast_nonneg D
  have hs := h1 T ((exp_le_exp.mpr (show 0.04 * log (log N) ≤ 0.4 * log (log N)
    by linarith)).trans (h2.trans ht))
  exact later_pair hd (Nat.pos_of_dvd_of_pos h hn) h hs rfl ht hr ha hw (by linarith)

/-- The remaining local obligation can use the same fixed rate as all
later comparisons. -/
def InitialEstimate : Prop :=
  ∃ ξ, Tiny ξ ∧ ∃ D, Spacious D ∧ ∀ᶠ N : ℕ in atTop, firstEst N D (localRate ξ)

theorem local_of_initial (h : InitialEstimate) : LocalEstimates := by
  obtain ⟨ξ,hx,D,hd,he⟩ := h
  exact ⟨D,hd.1,localRate ξ,localRate_pos hx,localRate_le hx,he.and (later_est hx hd)⟩

theorem comparison_of_initial (h : InitialEstimate) : Comparison :=
  comparison_of_local (local_of_initial h)

theorem main_of_initial (h : InitialEstimate) : Main :=
  main_of_local (local_of_initial h)


end

end Paper
end PierceResidues
