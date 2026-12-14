module

public import PierceLines

/-!
# Summing the errors of a progression over the units
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter ZMod
open scoped Classical

noncomputable section

variable {Y R D m a t : ℕ} {T ξ : ℝ}

theorem binMass_nonneg (Y R : ℕ) : 0 ≤ binMass Y R :=
  sum_nonneg fun _ _ => by positivity

theorem binMass_top (hy : 1 ≤ Y) (hr : 1 ≤ R) : binMass Y R ≤ 1 + log R :=
  le_trans (sum_le_sum_of_subset_of_nonneg (fun _ ha =>
    mem_Icc.mpr ⟨hy.trans (mem_Ico.mp ha).1,(mem_Ico.mp ha).2.le⟩) (fun _ _ _ => by positivity))
    (harmonic_initial hr)

theorem line_crude [NeZero m] (hd : 0 < D) (hy : 1 ≤ Y) (hr : 1 ≤ R) (ht : 0 < t) :
    ∑ v : (ZMod m)ˣ, |classMass Y R D t v - binMass Y R / ((D:ℝ)*t*m)| ≤
      (2*(1+log R)) / ((D:ℝ)*t) := by
  have mp := NeZero.pos m
  have hp : 0 ≤ binMass Y R / ((D:ℝ)*t*m) := div_nonneg (binMass_nonneg ..) (by positivity)
  refine le_trans (sum_le_sum fun v _ => (abs_sub ..).trans (add_le_add
    (abs_of_nonneg (classMass_nonneg Y R D t v)).le (abs_of_nonneg hp).le)) ?_
  rw [sum_add_distrib,two_mul,add_div]
  refine add_le_add (classMass_total hd hy hr ht) ?_
  rw [sum_const,nsmul_eq_mul,card_univ,card_units_eq_totient]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le _)) hp).trans ?_
  rw [← mul_div_assoc, mul_comm (m:ℝ), mul_div_mul_right _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (binMass_top hy hr) (by positivity)

theorem line_small (h : Scale ξ T) (hd : 0 < D) (hm : 0 < m) (hy : 1 ≤ Y)
    (ht : 0 < t) (h1 : log D ≤ 0.1*T) (h2 : log m ≤ 0.05*T)
    (h3 : 0.9*T ≤ log Y) (h4 : log t ≤ 0.25*T) :
    (m:ℝ) * (2 / Y) ≤ growth T (-0.00024) / D * slope t := by
  rw [slope, ← log_le_log_iff (by positivity)
    (by unfold growth; positivity), log_mul (by positivity) (by positivity),
    log_div (by norm_num) (by positivity), log_mul (by unfold growth; positivity) (by positivity),
    log_div (growth_pos ..).ne' (by positivity), growth_log,
    log_div (exp_pos _).ne' (by positivity), log_exp]
  linarith [h.large,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),log_natCast_nonneg t]

theorem line_large (h : Scale ξ T) (hd : 0 < D) (ht : 0 < t)
    (h1 : log R ≤ T) (h2 : 0.25*T ≤ log t) :
    (2*(1+log R)) / ((D:ℝ)*t) ≤ growth T (-0.00024) / D * slope t := by
  rw [slope,div_mul_div_comm]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hex : growth T 0.00025 ≤ exp (0.001 * log t) := exp_le_exp.mpr (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hex (growth_pos ..).le)
  rw [growth_mul]
  exact (le_trans (by linarith [h.large]) h.cheap).trans ((growth_le h.time).mpr
    (by linarith [h.small,h.sizes.1,h.sizes.2]))

theorem line_cost [NeZero m] (h : Scale ξ T) (hd : 0 < D)
    (hy : 1 ≤ Y) (hr : Y ≤ R) (ht : 0 < t) (hc : t.Coprime m)
    (h1 : log D ≤ 0.1*T) (h2 : log m ≤ 0.05*T)
    (h3 : 0.9*T ≤ log Y) (h4 : log R ≤ T) :
    ∑ v : (ZMod m)ˣ, |classMass Y R D t v - binMass Y R / ((D:ℝ)*t*m)| ≤
      growth T (-0.00024) / D * slope t := by
  rcases le_total (log t) (0.25*T) with he|he
  · refine le_trans (sum_le_sum fun v _ => unitLine_abel hd hy hr ht hc v) ?_
    rw [sum_const,nsmul_eq_mul,card_univ,card_units_eq_totient]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le _))
      (by positivity)).trans (line_small h hd (NeZero.pos m) hy ht h1 h2 h3 he)
  · exact (line_crude hd hy (hy.trans hr) ht).trans (line_large h hd ht h4 he)

end

end Paper
end PierceResidues
