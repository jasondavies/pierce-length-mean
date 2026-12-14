module

public import PierceDeparture

/-!
# The small gcd error and one further step
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B j X : ℕ} {ξ T σ M b : ℝ}

variable {Z : ℝ} {o k : ℕ} {f : Div n → Space B}

namespace Window

variable (W : Window ξ T) (ω : Weight N)

def sizeAt (f : Div n → Space B) (j : ℕ) := budget W.C (W.frame ω f j)

theorem remove_cost (s : OrderScale N ξ T) (hd : n ∣ N) (h : Start ξ T σ o f Z)
    (hb : log B ≤ T^50) (ho : o+2 ≤ j+1) (hj : (↑(j+1:ℕ):ℝ) ≤ T^20) :
    budget W.C (W.advance ω W.minus (W.frame ω f (j+1))) ≤
      growth T (-0.00000002)*W.sizeAt ω f j + poly T 4.525 * (σ^(j+1) * Z) ∧
    budget W.C (W.advance ω W.plus (W.advance ω W.minus (W.frame ω f (j+1)))) ≤
      growth T (-0.00000002)*W.sizeAt ω f j + poly T 4.525 * (σ^(j+1) * Z) := by
  have he := W.high_total ω s.toMomentScale hb (W.frame ω f j)
  have h0 := W.advance_basic ω W.plus s.toScale hb
    (W.advance ω W.afterHigh (W.frame ω f (j+1)))
  obtain ⟨h1,h2⟩ := W.departure ω W.minus W.plus s hd h ho hj
  rw [split_high,advance_add]
  constructor
  · exact (budget_add ..).trans (add_le_add (he.trans (mul_le_mul_of_nonneg_right
      ((growth_le s.time).mpr (by norm_num)) (budget_pos ..))) h1)
  refine (budget_add ..).trans (add_le_add (h0.trans ?_) h2)
  refine (mul_le_mul_of_nonneg_left he (growth_pos ..).le).trans ?_
  rw [← mul_assoc,growth_mul]
  exact mul_le_mul_of_nonneg_right ((growth_le s.time).mpr (by linarith [s.small]))
    (budget_pos ..)

theorem gap_price (s : OrderScale N ξ T) (hd : n ∣ N) (h : Start ξ T σ o f Z)
    (hb : log B ≤ T^50) (ho : o+2 ≤ j+1) (hj : (↑(j+2:ℕ):ℝ) ≤ T^20) :
    ∑ r, W.fee ω (W.frame ω f (j+1)) r ≤
      (growth T (-0.00000002)*W.sizeAt ω f (j+1) + poly T 4.525 * (σ^(j+2)*Z)) +
      (growth T (-0.00000002)*W.sizeAt ω f j + poly T 4.525 * (σ^(j+1)*Z)) +
      harmonic N*(growth T (-0.00000002)*W.sizeAt ω f j + poly T 4.525 * (σ^(j+1)*Z)) +
      growth T (-0.0004)*W.sizeAt ω f (j+1) := by
  have he := W.remove_cost ω s hd h hb ho ((Nat.cast_le.mpr (Nat.le_succ _)).trans hj)
  have he' := W.remove_cost ω s hd h hb (ho.trans (Nat.le_succ _)) hj
  rw [fee_eq,gap_eq]
  refine add_le_add (add_le_add ((budget_add ..).trans (add_le_add he'.1 he.2)) ?_)
    (W.penalty_total _ s.toScale)
  exact (edge_cost (ξ := ξ) (T := T) (fun r =>
    peak_pos W.C (W.advance ω W.minus (W.frame ω f (j+1)) r)) hd s.number).trans
    (mul_le_mul_of_nonneg_left he.1 (zero_le_one.trans (harmonic_one_le s.number)))

end Window


end

end Paper
end PierceResidues
