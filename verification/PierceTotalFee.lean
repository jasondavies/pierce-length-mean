module

public import PierceExpel

/-!
# The summed recurrence error with explicit rates
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B j X : ℕ} {ξ T σ M b : ℝ}

variable {Z : ℝ} {o k : ℕ} {f : Div n → Space B}

namespace OrderScale

variable (s : OrderScale N ξ T)
include s

theorem rate_one : growth T (-0.00000002) + growth T (-0.0004) ≤ growth T (-0.00000001) :=
  s.add_growth (by linarith [s.sizes.1,s.sizes.2,s.small])
    (by linarith [s.sizes.1,s.sizes.2,s.small])

theorem rate_two : growth T (-0.00000002) + harmonic N * growth T (-0.00000002) ≤
    growth T (-0.00000001) := by
  refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right s.cost (growth_pos ..).le)).trans ?_
  rw [growth_mul]
  exact s.add_growth (by linarith [s.sizes.1,s.sizes.2,s.small])
    (by linarith [s.sizes.1,s.sizes.2,s.small])

theorem rate_three : (2+harmonic N) * poly T 4.525 ≤ poly T 4.54 := by
  refine (mul_le_mul_of_nonneg_right (show 2+harmonic N ≤ 2*poly T 0.003 from by
    rw [two_mul]; exact add_le_add (s.cst (by norm_num)) s.small_cost) (poly_pos ..).le).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (s.cst (by norm_num))
    (poly_pos ..).le) (poly_pos ..).le).trans ?_
  rw [poly_mul,poly_mul]
  exact (poly_le s.largeT).mpr (by norm_num)

end OrderScale

namespace Window

variable (W : Window ξ T) (ω : Weight N)

theorem fee_bound (s : OrderScale N ξ T) (hd : n ∣ N) (h : Start ξ T σ o f Z)
    (hb : log B ≤ T^50) (ho : o+2 ≤ j+1) (hj : (↑(j+2:ℕ):ℝ) ≤ T^20) :
    ∑ r, W.fee ω (W.frame ω f (j+1)) r ≤
      growth T (-0.00000001) * (W.sizeAt ω f (j+1) + W.sizeAt ω f j) +
      poly T 4.54 * Z * σ^(j+1) := by
  have hp := h.nonneg
  have hz := h.pos
  have he : poly T 4.525 * (σ^(j+2)*Z) ≤ poly T 4.525 * (σ^(j+1)*Z) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hp h.max (by omega)) hz) (poly_pos ..).le
  have h1 := mul_le_mul_of_nonneg_right s.rate_one
    (show 0 ≤ W.sizeAt ω f (j+1) from budget_pos ..)
  have h2 := mul_le_mul_of_nonneg_right s.rate_two
    (show 0 ≤ W.sizeAt ω f j from budget_pos ..)
  have h3 := mul_le_mul_of_nonneg_right s.rate_three (by positivity : 0 ≤ σ^(j+1)*Z)
  exact (W.gap_price ω s hd h hb ho hj).trans (by linarith only [he,h1,h2,h3])

theorem iter_price (s : OrderScale N ξ T) (hd : n ∣ N) (h : Start ξ T σ o f Z)
    (hb : log B ≤ T^50) (hj : (↑(o+j+3:ℕ):ℝ) ≤ T^20) (hm : poly T 4.54*Z ≤ M) :
    ∑ r, W.fee ω (W.frame ω f (o+j+2)) r ≤
      growth T (-0.00000001) * (W.sizeAt ω f (o+j+2) + W.sizeAt ω f (o+j+1)) +
      M * σ^(j+1) := by
  refine (W.fee_bound ω s hd h hb (j := o+j+1) (by omega) hj).trans
    (add_le_add (le_refl _) ?_)
  have := h.pos
  have := h.nonneg
  exact mul_le_mul hm (pow_le_pow_of_le_one h.nonneg h.max (by omega)) (by positivity)
    ((mul_nonneg (poly_pos ..).le h.pos).trans hm)

end Window


end

end Paper
end PierceResidues
