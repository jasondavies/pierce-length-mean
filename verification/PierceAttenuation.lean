module

public import PierceLevel

/-!
# Savings in normalized energy at two fixed conductors
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter

noncomputable section

open PierceResidues.Fourier

variable {ξ T u : ℝ} {l m g : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

theorem density_factor (h : Scale ξ T) (hm : 0 < m)
    (hl : 0.001*T ≤ log m) (hu : log m ≤ T^50) (ha : u ≤ exp (0.1 * log m)) :
    u * (√(m:ℝ) / m.totient) ≤ growth T (-0.0003) := by
  have hp : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have eq : exp (0.1 * log m) * (√(m:ℝ) / m.totient) =
      exp (-0.4 * log m) * ((m:ℝ) / m.totient) := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    congr 1
    have ht : √(m:ℝ) = exp (0.5 * log m) := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
        ← exp_nat_mul]
      norm_num
      rw [show 2 * (1 / 2 * log m) = log m by ring, exp_log (by positivity)]
    rw [ht, ← exp_add]
    conv_rhs => arg 2; rw [← exp_log (by positivity : 0 < (m:ℝ))]
    rw [← exp_add]
    congr 1
    ring
  refine (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ √(m:ℝ) / m.totient)).trans ?_
  rw [eq]
  refine le_trans (mul_le_mul_of_nonneg_left (h.phi m hm hu) (exp_pos _).le) ?_
  rw [growth, growth, ← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right (h.sizes.1.trans (h.sizes.2.trans h.small)) h.time.le,h.time]

theorem diagonal_factor (h : Scale ξ T) (hm : 0 < m)
    (hl : 0.001*T ≤ log m) (hu : log m ≤ T^50) (ha : u ≤ exp (0.1 * log m)) :
    u * ((m:ℝ) / (m.totient:ℝ)^2) ≤ growth T (-0.0006) := by
  have lo : 1 ≤ exp (0.1 * log m) := one_le_exp_iff.mpr (by linarith [h.time])
  have he := density_factor h hm hl hu (le_refl _)
  refine le_trans (mul_le_mul_of_nonneg_right (ha.trans (le_self_pow₀ lo (by decide : 2 ≠ 0)))
    (by positivity : 0 ≤ (m:ℝ) / (m.totient:ℝ)^2)) ?_
  have hh := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,div_pow,growth_pow] at hh
  rw [Real.sq_sqrt (by positivity), Nat.cast_ofNat, show (2:ℝ)*(-0.0003) = -0.0006 by norm_num] at hh
  exact hh

theorem economical_sq (d : Alphabet m X) (he : Economical ξ T d) :
    d.mass^2 ≤ growth T (8*gamma ξ) := by
  have hn : 0 ≤ d.mass := sum_nonneg fun _ _ => norm_nonneg _
  refine (pow_le_pow_left₀ hn he.mass 2).trans ?_
  rw [growth_pow, Nat.cast_ofNat, show 2 * (4*gamma ξ) = 8 * gamma ξ by ring]

theorem threshold_sq (T : ℝ) : Threshold T ^ 2 = growth T (-0.0000002) := by
  rw [Threshold,cutRate,growth_pow]
  norm_num

theorem small_numeric (h : Scale ξ T) {a b c d E : ℝ}
    (ha : a ≤ growth T (8 * gamma ξ)) (hb : b ≤ growth T (8 * gamma ξ))
    (hc : c ≤ growth T (-0.0003)) (hd : d ≤ growth T (-0.0003))
    (na : 0 ≤ a) (nc : 0 ≤ c) (nd : 0 ≤ d) (ne : 0 ≤ E) :
    Threshold T ^ 2 * (a * E) + b * (2 * (c * d * (a * E)) +
      2 * (Threshold T ^ 2 * E)) ≤ growth T (-cutRate) * E := by
  rw [threshold_sq]
  have ht : 2 ≤ growth T (gamma ξ) := by linarith [h.large,h.cheap]
  have he : 0 ≤ growth T (-0.0000002) := (growth_pos ..).le
  refine le_trans (b := growth T (-0.0000002) * (growth T (8*gamma ξ)*E) +
    growth T (8*gamma ξ)*(growth T (gamma ξ)*(growth T (-0.0003)*growth T (-0.0003)*
    (growth T (8*gamma ξ)*E)) + growth T (gamma ξ)*(growth T (-0.0000002)*E))) ?_ ?_
  · have := (growth_pos T (-0.0003)).le
    have := (growth_pos T (8*gamma ξ)).le
    have := (growth_pos T (gamma ξ)).le
    gcongr
  · simp only [← mul_assoc, growth_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ ne
    rw [mul_add, growth_mul, growth_mul]
    have ga := h.sizes.1.trans (h.sizes.2.trans h.small)
    refine le_trans (add_le_add le_rfl (h.add_growth (r := -0.00000015) (by linarith) (by linarith))) ?_
    exact h.add_growth (by unfold cutRate; linarith) (by unfold cutRate; linarith)

theorem large_numeric (h : Scale ξ T) {a b c E : ℝ}
    (ha : a ≤ growth T (8 * gamma ξ)) (hb : b ≤ growth T (8 * gamma ξ))
    (hc : c ≤ growth T (-0.0006))
    (na : 0 ≤ a) (nc : 0 ≤ c) (ne : 0 ≤ E) :
    (Threshold T ^ 2 + b * c) * (a * E) ≤ growth T (-cutRate) * E := by
  rw [threshold_sq]
  have he : 0 ≤ growth T (-0.0000002) := (growth_pos ..).le
  have h1 := (growth_pos T (-0.0006)).le
  have h2 := (growth_pos T (8*gamma ξ)).le
  refine le_trans (b := (growth T (-0.0000002) + growth T (8*gamma ξ)*growth T (-0.0006)) *
    (growth T (8*gamma ξ)*E)) (by gcongr) ?_
  rw [← mul_assoc, add_mul, growth_mul, growth_mul, growth_mul]
  have ga := h.sizes.1.trans (h.sizes.2.trans h.small)
  exact mul_le_mul_of_nonneg_right
    (h.add_growth (by unfold cutRate; linarith) (by unfold cutRate; linarith)) ne

end

end Paper
end PierceResidues
