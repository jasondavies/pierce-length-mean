module

public import PierceDisjoint

/-!
# Vanishing independent probability of the full rational word support
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


open scoped Topology

variable {s : Finset (Finset ℕ)} {x : ℝ}

theorem sparse_grid_words (hn : 1 ≤ N) (hl : 100 ≤ log N) (hx : 10*√(log N) ≤ log X)
    (hs : s.card ≤ N) : prob 1 X (· ∈ s) ≤ 2*exp (-0.1*√(log N)) := by
  have he := sq_sqrt (log_natCast_nonneg N)
  have hp := sqrt_nonneg (log N)
  have h1 : 10 ≤ √(log N) := by nlinarith
  have h2 : 100 ≤ log X := by linarith
  refine (sparse_words h2 hs).trans ?_
  rw [two_mul]
  refine add_le_add (exp_le_exp.mpr (by linarith)) ?_
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (exp_pos _).ne',log_exp]
  nlinarith [sq_nonneg (log X - 10*√(log N)),
    mul_le_mul_of_nonneg_right hx hp]

theorem support_scale (hb : 0 < b) : ∀ᶠ N : ℕ in atTop,
    10*√(log N) ≤ b*(log N/log (log N)) := by
  filter_upwards [sqrt_log_large (10/b),loglogN_top.eventually (eventually_gt_atTop 0)]
    with N h hs
  rw [div_mul_eq_mul_div,div_le_iff₀ hb] at h
  rw [← mul_div_assoc,le_div_iff₀ hs]
  linarith [mul_le_mul_of_nonneg_right h (sqrt_nonneg (log N)),
    congrArg (b * ·) (sq_sqrt (log_natCast_nonneg N))]

theorem word_escape {d x : ℕ → ℕ} {S : ℕ → Finset (Finset ℕ)} (hd : Tendsto d atTop atTop)
    (hb : 0 < b) (h : ∀ᶠ i in atTop, b*(log (d i)/log (log (d i))) ≤ log (x i) ∧
      (S i).card ≤ d i) :
    Tendsto (fun i => prob 1 (x i) (· ∈ S i)) atTop (𝓝 0) := by
  have lim := ((tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_sqrt_atTop.comp (logN_top.comp hd)).const_mul_atTop
      (by norm_num : (0:ℝ) < 0.1))).const_mul 2)
  rw [mul_zero] at lim
  refine squeeze_zero' (Eventually.of_forall fun _ => sum_nonneg fun _ _ => mass_nonneg ..) ?_ lim
  filter_upwards [h,hd.eventually (support_scale hb),hd.eventually (eventually_ge_atTop 1),
    (logN_top.comp hd).eventually (eventually_ge_atTop 100)] with i h1 h2 h3 h4
  simpa only [Function.comp_def,neg_mul] using sparse_grid_words h3 h4 (h2.trans h1.1) h1.2

def gridSupport (N X : ℕ) := (full N).image (digits N X)

theorem gridSupport_limit {d x : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hb : 0 < b) (h : ∀ᶠ i in atTop, b*(log (d i)/log (log (d i))) ≤ log (x i)) :
    Tendsto (fun i => prob 1 (x i) (· ∈ gridSupport (d i) (x i))) atTop (𝓝 0) :=
  word_escape hd hb (h.mono fun i hi =>
    ⟨hi,card_image_le.trans (full_card (d i)).le⟩)


end

end Paper
end PierceResidues
