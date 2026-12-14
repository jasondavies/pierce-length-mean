module

public import PierceSharpExit

/-!
# Coefficient of the low-conductor term in (4.13)
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {f : Div n → Space B} {ε : ℝ}

def lowCost (N : ℕ) (T : ℝ) := (2+harmonic N)*leaveCost N T

theorem lowCost_pos (N : ℕ) (T : ℝ) : 0 ≤ lowCost N T :=
  mul_nonneg (by unfold harmonic; positivity) (leaveCost_pos ..)

theorem lowCost_bound (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, 0 < N → log N ≤ T^50 → lowCost N T ≤ poly T (4.5+ε) := by
  have hp : 0 < ε/3 := by positivity
  filter_upwards [harmonic_uniform hp,leaveCost_bound hp,poly_constant hp 2]
    with T h1 h2 h3 N hn hl
  have hh := h1 N hn hl
  have hc : 2+harmonic N ≤ 2*poly T (ε/3) := by linarith
  have hb := (poly_pos T (ε/3)).le
  refine (mul_le_mul (hc.trans (mul_le_mul_of_nonneg_right h3 hb)) (h2 N hn hl)
    (leaveCost_pos ..) (by positivity)).trans ?_
  rw [poly_mul,poly_mul]
  exact le_of_eq (by congr 1; ring)

theorem OrderScale.absorb_low (s : OrderScale N ξ T) (hs : 3/4 ≤ σ) :
    (2+harmonic N)*growth T (-0.002*ξ) ≤ growth T (-0.001*ξ) * σ^2 := by
  have ht : 6 ≤ growth T (gamma ξ) := le_trans (by linarith [s.large]) s.cheap
  have hh := s.cost
  have hh' : 2+harmonic N ≤ growth T (gamma ξ) * growth T (gamma ξ) * σ^2 := by
    have z : 6*(3/4:ℝ)^2 ≥ 2 := by norm_num
    have w : 2 ≤ growth T (gamma ξ)*σ^2 := z.trans
      (mul_le_mul ht (pow_le_pow_left₀ (by norm_num) hs _) (sq_nonneg _)
        (growth_pos ..).le)
    rw [mul_assoc]
    exact le_trans (by linarith : 2+harmonic N ≤ growth T (gamma ξ) * 2)
      (mul_le_mul_of_nonneg_left w (growth_pos ..).le)
  refine (mul_le_mul_of_nonneg_right hh' (growth_pos ..).le).trans ?_
  rw [mul_right_comm,growth_mul,growth_mul]
  exact mul_le_mul_of_nonneg_right ((growth_le s.time).mpr
    (by linarith [s.gamma_le,s.rho_le,s.pos])) (sq_nonneg _)

namespace Window

theorem leaveBound_mono (hs : 3/4 ≤ σ) (hu : σ ≤ 1) (hi : 2 ≤ j) (N : ℕ) (ξ T : ℝ) :
    leaveBound N ξ T σ (j+1) f ≤ leaveBound N ξ T σ j f := by
  have hp : 0 ≤ σ := by linarith
  have ha := leaveCost_pos N T
  have hb := entrySize_pos (j+1) f
  have hc := volume_pos f
  have hd := growth_pos T (-0.002*ξ)
  exact mul_le_mul (pow_le_pow_of_le_one hp hu (by omega))
    (add_le_add_left (mul_le_mul_of_nonneg_left (entrySize_mono hi f) ha) _)
    (by positivity) (by positivity)

theorem leaveBound_cost (s : OrderScale N ξ T) (hs : 3/4 ≤ σ) (hu : σ ≤ 1) :
    (2+harmonic N)*leaveBound N ξ T σ (j+1) f ≤
      growth T (-0.001*ξ) * (σ^(j+3)*volume f) + lowCost N T * σ^j * entrySize (j+1) f := by
  have hp : 0 ≤ σ := by linarith
  have h1 := mul_le_mul_of_nonneg_right (s.absorb_low hs)
    (mul_nonneg (pow_nonneg hp (j+1)) (volume_pos f))
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hp hu (Nat.le_succ j)) (lowCost_pos N T)) (entrySize_pos (j+1) f)
  unfold lowCost at h2 ⊢
  unfold leaveBound
  rw [show j+3 = (j+1)+2 by omega,pow_add]
  rw [Nat.succ_eq_add_one] at h2
  linear_combination h1 + h2

variable (W : Window ξ T) (ω : Weight N)

theorem remove_sharp (s : OrderScale N ξ T) (hd : n ∣ N)
    (hs : 3/4 ≤ σ) (hm : ∀ r, speed σ (f r))
    (hb : log B ≤ T^50) (hi : 2 ≤ j+1) (hj : (↑(j+1:ℕ):ℝ) ≤ T^20) :
    budget W.C (W.advance ω W.minus (W.frame ω f (j+1))) ≤
      growth T (-0.00000002)*W.sizeAt ω f j + leaveBound N ξ T σ (j+1) f ∧
    budget W.C (W.advance ω W.plus (W.advance ω W.minus (W.frame ω f (j+1)))) ≤
      growth T (-0.00000002)*W.sizeAt ω f j + leaveBound N ξ T σ (j+1) f := by
  have he := W.high_total ω s.toMomentScale hb (W.frame ω f j)
  have h0 := W.advance_basic ω W.plus s.toScale hb
    (W.advance ω W.afterHigh (W.frame ω f (j+1)))
  obtain ⟨h1,h2⟩ := W.leave_low ω W.minus W.plus s hd hs hm hi hj
  rw [split_high,advance_add]
  constructor
  · exact (budget_add ..).trans (add_le_add (he.trans (mul_le_mul_of_nonneg_right
      ((growth_le s.time).mpr (by norm_num)) (budget_pos ..))) h1)
  refine (budget_add ..).trans (add_le_add (h0.trans ?_) h2)
  refine (mul_le_mul_of_nonneg_left he (growth_pos ..).le).trans ?_
  rw [← mul_assoc,growth_mul]
  exact mul_le_mul_of_nonneg_right ((growth_le s.time).mpr (by linarith [s.small]))
    (budget_pos ..)

end Window

end

end Paper
end PierceResidues
