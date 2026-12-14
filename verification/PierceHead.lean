module

public import PierceExtendCost

/-!
# Uniform room for the intermediate logarithmic scales
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


variable {t : ℝ} {i : ℕ}

structure Head (N D : ℕ) (ξ t : ℝ) : Prop extends Tiny ξ where
  base : 2 ≤ D
  large : 100 ≤ t
  cell : 100 * log D ≤ poly t 0.1
  light : 64 ≤ 0.0000001 * nu ξ * poly t 0.5
  cost : 1 ≤ 0.000000008 * nu ξ * poly t 0.1
  bins : ∀ T, poly t 0.1 ≤ T → BinScale N ξ T

theorem head_eventually (hx : Tiny ξ) (hd : 2 ≤ D) :
    ∀ᶠ N : ℕ in atTop, ∀ t, 0.1*√(log N) ≤ t → Head N D ξ t := by
  have he : ∀ᶠ t : ℝ in atTop, 100 ≤ t ∧ 100 * log D ≤ poly t 0.1 ∧
      64 ≤ 0.0000001 * nu ξ * poly t 0.5 ∧ 1 ≤ 0.000000008 * nu ξ * poly t 0.1 := by
    have hp := nu_pos hx
    filter_upwards [eventually_ge_atTop 100,poly_constant (by norm_num : (0:ℝ) < 0.1) (100 * log D),
      poly_constant (by norm_num : (0:ℝ) < 0.5) (64/(0.0000001 * nu ξ)),
      poly_constant (by norm_num : (0:ℝ) < 0.1) (1/(0.000000008 * nu ξ))] with t h1 h2 h3 h4
    exact ⟨h1,h2,(div_le_iff₀' (by positivity)).mp h3,(div_le_iff₀' (by positivity)).mp h4⟩
  obtain ⟨x,hx'⟩ := eventually_atTop.mp he
  filter_upwards [bin_eventually hx,scale_floor,
    (scale_top (by norm_num : (0:ℝ) < 0.4)).eventually (eventually_ge_atTop x)] with N hs hl h t ht
  have h1 : exp (0.4*log (log N)) ≤ t := hl.trans (le_trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sqrt_nonneg _)) ht)
  obtain ⟨h2,h3,h4,h5⟩ := hx' t (h.trans h1)
  refine ⟨hx,hd,h2,h3,h4,h5,fun T hT => hs T (le_trans ?_ hT)⟩
  rw [poly,growth,exp_le_exp]
  have h6 := (le_log_iff_exp_le (by linarith : 0 < t)).mpr h1
  linarith

theorem poly_power (t c : ℝ) (k : ℕ) : poly t c ^ k = poly t (k*c) := growth_pow ..

namespace Head

variable (h : Head N D ξ t)
include h

theorem counts (hs : poly t 0.1 ≤ T) : 1.30*t ≤ T^20 := by
  refine le_trans ?_ (pow_le_pow_left₀ (poly_pos ..).le hs 20)
  rw [poly_power,show (20:ℕ)* (0.1:ℝ) = ↑(2:ℕ) by norm_num,poly_nat (by linarith [h.large])]
  nlinarith [h.large]

theorem conductors (hs : poly t 0.1 ≤ T) (hc : log C = t) :
    log (spaceSize 1 C) ≤ T^50 := by
  have hp := Nat.floor_le (show 0 ≤ 1.30*width 1 C from
    mul_nonneg (by norm_num) (by simp [width,log_natCast_nonneg]))
  rw [width,Nat.cast_one,log_one,sub_zero,hc] at hp
  rw [spaceSize,Nat.cast_pow,log_pow,width,Nat.cast_one,log_one,sub_zero,hc]
  refine le_trans (mul_le_mul_of_nonneg_right hp (by linarith [h.large])) ?_
  refine le_trans ?_ (pow_le_pow_left₀ (poly_pos ..).le hs 50)
  rw [poly_power,show (50:ℕ)* (0.1:ℝ) = ↑(5:ℕ) by norm_num,poly_nat (by linarith [h.large])]
  refine le_trans ?_ (pow_le_pow_right₀ (by linarith [h.large] : 1 ≤ t) (by decide : 3 ≤ 5))
  nlinarith [mul_le_mul_of_nonneg_right h.large (sq_nonneg t)]

theorem floor_cost (hR : log R ≤ poly t 0.1) :
    2*(1+log R)^5 ≤ 0.0000001*nu ξ*t := by
  have hs := poly_one (by linarith [h.large] : 1 ≤ t) (by norm_num : (0:ℝ) ≤ 0.1)
  have hl := log_natCast_nonneg R
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith)
    (show 1+log R ≤ 2*poly t 0.1 by linarith) 5) (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [mul_pow,poly_power,show (5:ℕ)*(0.1:ℝ) = 0.5 by norm_num]
  have he := mul_le_mul_of_nonneg_right h.light (poly_pos t 0.5).le
  rw [mul_assoc (0.0000001 * _),poly_mul,show (0.5:ℝ)+0.5 = ↑(1:ℕ) by norm_num,
    poly_nat (by linarith [h.large]),pow_one] at he
  linarith

theorem next (hs : poly t 0.1 ≤ level D i) :
    ∃ a : ℕ, a < i ∧ 0.9 * level D i ≤ level D a ∧ level D a ≤ 0.92 * level D i := by
  have hi := (poly_pos ..).trans_le hs
  obtain ⟨a,h1,h2⟩ := level_round h.base (show 0 ≤ 0.9*level D i by positivity)
  have h3 : level D a ≤ 0.92 * level D i := by linarith [h.cell]
  exact ⟨a,lt_of_not_ge fun hh => by linarith [level_mono hh D],h1,h3⟩

end Head


end

end Paper
end PierceResidues
