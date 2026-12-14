module

public import PierceGaussianExponent

/-!
# Convergence of the count characteristic functions on both rational grids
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

theorem angle_limit (t : ℝ) : Tendsto (fun X => angle X t) atTop (𝓝 0) :=
  (tendsto_sqrt_atTop.comp logN_top).const_div_atTop t

theorem small_angle (t : ℝ) : ∀ᶠ X : ℕ in atTop, |angle X t| ≤ 1 :=
  (angle_limit t).abs.eventually_le_const (by norm_num)

theorem exponent_limit (t : ℝ) :
    Tendsto (fun X => countExponent X (angle X t)) atTop (𝓝 (-(t:ℂ)^2/2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_sqrt_atTop.comp logN_top).const_div_atTop (2*|t|+3*|t|^3))
  filter_upwards [eventually_ge_atTop 2,small_angle t] with X hx hy
  exact exponent_error hx hy

theorem char_close {f g : ℕ → ℂ} {z : ℂ} {e : ℕ → ℝ} (h : Tendsto g atTop (𝓝 z))
    (he : Tendsto e atTop (𝓝 0)) (hh : ∀ᶠ X in atTop, ‖f X - g X‖ ≤ e X) :
    Tendsto f atTop (𝓝 z) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  have lim := he.add h
  rw [zero_add] at lim
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [hh] with X hX
  exact (norm_sub_le_norm_sub_add_norm_sub (f X) (g X) z).trans (add_le_add hX le_rfl)

theorem independent_limit (t : ℝ) :
    Tendsto (fun X => modelChar X t) atTop (𝓝 (Complex.exp (-(t:ℂ)^2/2))) := by
  have he := ((angle_limit t).pow 2).const_mul 8
  norm_num at he
  refine char_close (exponent_limit t).cexp he ?_
  filter_upwards [eventually_ge_atTop 1,small_angle t] with X hx hy
  exact poisson_bound hx hy

theorem cutoff_ratio (hx : cutoffRange N X) (hs : 0 < log (log N)) :
    96*log (log N) ≤ log N / log X := by
  have hp : 0 < log X := by linarith [cutoff_log hx.1]
  rw [le_div_iff₀ hp,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp hx.2

/-- Both the denominator and the cutoff may vary along a sequence, and
the choice between the full and reduced grids may vary too. -/
theorem grid_limit {d x : ℕ → ℕ} {s : ℕ → Finset ℕ} (hd : Tendsto d atTop atTop)
    (hx : Tendsto x atTop atTop)
    (hg : ∀ᶠ i in atTop, cutoffRange (d i) (x i) ∧ Grid (d i) (s i)) (t : ℝ) :
    Tendsto (fun i => gridChar (d i) (x i) (s i) t) atTop (𝓝 (Complex.exp (-(t:ℂ)^2/2))) := by
  obtain ⟨D,_,c,C,hc,hC,he⟩ := comparison
  have htop := ((loglogN_top.comp hd).const_mul_atTop (by norm_num : (0:ℝ) < 96)).const_mul_atTop hc
  have lim := ((tendsto_exp_neg_atTop_nhds_zero.comp htop).const_mul C).const_mul 2
  rw [mul_zero,mul_zero] at lim
  refine char_close ((independent_limit t).comp hx) lim ?_
  filter_upwards [hg,hd.eventually he,hd.eventually (eventually_ge_atTop 1),
    (loglogN_top.comp hd).eventually (eventually_gt_atTop 0)]
    with i hg' hh hn hs
  have hp : 1 ≤ x i := Nat.le_trans (by decide : 1 ≤ 2) hg'.1.1
  obtain ⟨H,hH,hb⟩ := match_grid hg'.2 hn hp ((hh _ hg'.1).1 _ hg'.2).1
  refine (hH.char_bound hp hb t).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC.le) (by norm_num))
  rw [neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (cutoff_ratio hg'.1 hs) hc.le)


end

end Paper
end PierceResidues
