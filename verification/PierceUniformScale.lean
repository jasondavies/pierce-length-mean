module

public import PierceRestart

/-!
# Uniformity of the ordered estimates in the original denominator
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

/-- Every fixed positive denominator satisfies the scale conditions eventually. -/
theorem order_fixed (hξ : Tiny ξ) (hN : 0 < N) :
    ∀ᶠ T : ℝ in atTop, OrderScale N ξ T := by
  filter_upwards [moments_eventually hξ,eventually_ge_atTop (log N),profile_scale,
    slow_constant hξ.gamma_pos (16*gcdRate N 0.001),
    poly_constant (by norm_num : (0:ℝ) < 0.003) (harmonic N),
    poly_constant (by norm_num : (0:ℝ) < 0.003) 1000000] with T hs h1 h2 h3 h4 h5
  exact ⟨⟨hs,hN,by linarith [hs.big,hs.time],h3⟩,h2,h4,h5⟩

/-- Use (log N)^(1/25) as the only lower bound on the scale depending
on N. The threshold for T depends on ξ alone. -/
theorem order_uniform (hξ : Tiny ξ) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, 0 < N → (log N)^(1/25:ℝ) ≤ T → OrderScale N ξ T := by
  obtain ⟨x,hx⟩ := eventually_atTop.mp (order_eventually hξ)
  have hsmall : ∀ᶠ T : ℝ in atTop, ∀ N ∈ Icc 1 (x+1), OrderScale N ξ T :=
    (eventually_all_finset _).mpr (fun _ h => order_fixed hξ (mem_Icc.mp h).1)
  filter_upwards [hsmall] with T hs N hn ht
  by_cases he : N ≤ x
  · exact hs N (mem_Icc.mpr ⟨hn,by omega⟩)
  by_cases h : N = 1
  · subst N
    exact hs 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩)
  have hl : 0 < log N := log_pos (by exact_mod_cast (show 1 < N by omega))
  apply hx N (by omega) T
  rwa [rpow_def_of_pos hl,mul_comm,show (1:ℝ)/25 = 0.04 by norm_num] at ht

def conductorCap (T : ℝ) := ⌊exp (T^50)⌋₊
def inputCap (T : ℝ) := ⌊exp (T^50/2)⌋₊

theorem cap_positive (T : ℝ) : 1 ≤ inputCap T :=
  (Nat.one_le_floor_iff _).mpr (one_le_exp_iff.mpr (by positivity))

theorem cap_log (T : ℝ) : log (conductorCap T) ≤ T^50 := by
  have hp : 1 ≤ conductorCap T :=
    (Nat.one_le_floor_iff _).mpr (one_le_exp_iff.mpr (by positivity))
  exact (log_le_iff_le_exp (Nat.cast_pos.mpr hp)).mpr (Nat.floor_le (exp_pos _).le)

theorem cap_room (ht : 2 ≤ T) (hc : 0 < C) (hx : log C ≤ T) (hj : (j:ℝ) ≤ T^20) :
    inputCap T * C^j ≤ conductorCap T := by
  have hq := cap_positive T
  have hl : log (inputCap T) ≤ T^50/2 :=
    (log_le_iff_le_exp (Nat.cast_pos.mpr hq)).mpr (Nat.floor_le (exp_pos _).le)
  have hv : (j:ℝ)*log C ≤ T^21 := by
    rw [show 21 = 20 + 1 by rfl,pow_succ]
    exact mul_le_mul hj hx (log_natCast_nonneg _) (by positivity)
  have hu : 2*T^21 ≤ T^50 := by
    refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ T^21)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by linarith) (by decide)
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_pow,← log_le_iff_le_exp (by positivity),
    log_mul (by positivity) (by positivity),log_pow]
  linarith

theorem poly_real (ht : 0 < T) (b : ℝ) : poly T b = T^b := by
  rw [poly,growth,rpow_def_of_pos ht,mul_comm]

end

end Paper
end PierceResidues
