module

public import PierceBernoulli

/-!
# A uniform second-order expansion at the normal scale
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


variable {y t : ℝ}

theorem cubic_error (hy : |y| ≤ 1) :
    ‖cisReal y - 1 - (y:ℂ)*Complex.I + (y:ℂ)^2/2‖ ≤ 3*|y|^3 := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp ((y:ℂ)*Complex.I) 3
  have he : ‖(y:ℂ)*Complex.I‖ = |y| := by simp
  have h1 : cisReal y - 1 - (y:ℂ)*Complex.I + (y:ℂ)^2/2 =
      Complex.exp ((y:ℂ)*Complex.I) - ∑ m ∈ range 3, ((y:ℂ)*Complex.I)^m / ↑m.factorial := by
    norm_num [sum_range_succ,Nat.factorial,cisReal,mul_pow,Complex.I_sq]
    ring
  rw [h1]
  refine h.trans ?_
  rw [he,mul_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr hy).trans
    (by linarith [exp_one_lt_d9])) (by positivity)

theorem gaussian_scale (hx : 0 < log X) (t : ℝ) :
    (↑(log X):ℂ) * (angle X t:ℂ)^2 = (t:ℂ)^2 := by
  have he : log X * angle X t ^ 2 = t^2 := by
    rw [angle,div_pow,sq_sqrt hx.le,mul_div_cancel₀ _ hx.ne']
  exact_mod_cast he

theorem angle_cubic (hx : 0 < log X) (t : ℝ) :
    log X * |angle X t|^3 = |t|^3 / √(log X) := by
  rw [angle,abs_div,abs_of_pos (sqrt_pos_of_pos hx),div_pow,pow_succ (√(log X)) 2,sq_sqrt hx.le]
  field_simp

theorem exponent_error (hx : 2 ≤ X) (hy : |angle X t| ≤ 1) :
    ‖countExponent X (angle X t) - (-(t:ℂ)^2/2)‖ ≤
      (2*|t|+3*|t|^3) / √(log X) := by
  have hL : 0 < log X := by linarith [cutoff_log hx]
  have hm := mu_bounds le_rfl (show 1 ≤ X by omega)
  simp only [Nat.cast_one,log_one,sub_zero] at hm
  have h0 : ‖((mu 1 X : ℂ) - (↑(log X):ℂ))‖ ≤ 1 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hm.1,hm.2]
  let y := angle X t
  let r := cisReal y - 1 - (y:ℂ)*Complex.I + (y:ℂ)^2/2
  have he : countExponent X y - (-(t:ℂ)^2/2) =
      ((mu 1 X:ℂ) - (↑(log X):ℂ)) * (cisReal y-1) + (↑(log X):ℂ)*r := by
    rw [← gaussian_scale hL t]
    unfold countExponent r
    push_cast
    unfold y
    ring
  rw [he]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL]
  refine le_trans (add_le_add (mul_le_mul h0 (cis_small hy) (norm_nonneg _) zero_le_one)
    (mul_le_mul_of_nonneg_left (cubic_error hy) hL.le)) (le_of_eq ?_)
  rw [mul_left_comm (log X),angle_cubic hL]
  change 1*(2*|angle X t|) + _ = _
  rw [angle,abs_div,abs_of_pos (sqrt_pos_of_pos hL)]
  ring


end

end Paper
end PierceResidues
