module

public import PierceMulti

/-!
# Summing the exceptional-bin estimates without a factor for the number of bins
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


theorem BinScale.reserve (s : BinScale N ξ T) : 100*(1+T) ≤ growth T (nu ξ) := by
  have h : 1+T ≤ (1+T)^4 := le_self_pow₀ (by linarith [s.time]) (by decide)
  exact le_trans (by linarith [s.time]) s.spare

theorem BinScale.add (s : BinScale N ξ T) {p q r : ℝ}
    (hp : p + nu ξ ≤ r) (hq : q + nu ξ ≤ r) :
    growth T p + growth T q ≤ growth T r := by
  have he : 2 ≤ growth T (nu ξ) := le_trans (by linarith [s.time]) s.reserve
  refine le_trans (add_le_add ((growth_le s.time).mpr (show p ≤ r - nu ξ by linarith))
    ((growth_le s.time).mpr (show q ≤ r - nu ξ by linarith))) ?_
  rw [← two_mul]
  refine le_trans (mul_le_mul_of_nonneg_right he (growth_pos ..).le) (le_of_eq ?_)
  rw [growth_mul, add_sub_cancel]

namespace Tiling

variable (P : Tiling D ξ T A C) {J : Slot ξ T}

theorem mass_sum : ∑ J ∈ P.bins, binMass J.Y J.R ≤ 1+T := by
  change ∑ J ∈ P.bins, ∑ a ∈ J.all, 1/(a:ℝ) ≤ _
  rw [P.sum_bins]
  have h : Ico A C ⊆ Icc 1 C := fun _ h =>
    mem_Icc.mpr ⟨P.pos.trans_le (mem_Ico.mp h).1,(mem_Ico.mp h).2.le⟩
  exact le_trans (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity))
    ((harmonic_initial (P.pos.trans_le P.order)).trans (by linarith [P.top]))

theorem tilted_narrow (s : BinScale N ξ T) (hj : J ∈ P.bins) :
    growth T (nu ξ) * binMass J.Y J.R ≤ growth T (-8*nu ξ) := by
  have h : 8 ≤ growth T (nu ξ) := le_trans (by linarith [s.time]) s.reserve
  refine le_trans (mul_le_mul_of_nonneg_left ((P.narrow _ hj).trans
    (mul_le_mul_of_nonneg_right h (growth_pos ..).le)) (growth_pos ..).le) ?_
  rw [growth_mul,growth_mul]
  exact (growth_le s.time).mpr (by unfold nu; linarith)

theorem total_rare (s : BinScale N ξ T) :
    ∑ J ∈ P.bins, J.rareWeight N (growth T (nu ξ)) ≤ growth T (-5*nu ξ) := by
  let z := growth T (nu ξ)
  have hz := growth_pos T (nu ξ)
  have hn := nu_pos s.toTiny
  have ha (J : Slot ξ T) (hj : J ∈ P.bins) :
      J.rareWeight N z ≤ z * priceBad N J + (3*growth T (-8*nu ξ)*z)*binMass J.Y J.R := by
    have h := P.tilted_narrow s hj
    have he : growth T (-8*nu ξ) ≤ 1 := by
      rw [← growth_zero T,(growth_le s.time)]
      linarith
    refine (J.rare_bound hz.le (h.trans he)).trans (add_le_add le_rfl ?_)
    rw [sq, mul_assoc (3*_),mul_assoc (3:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h
      (mul_pos hz J.mass_pos).le) (by norm_num)
  refine le_trans (sum_le_sum ha) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (P.total_bad s) hz.le)
    (mul_le_mul_of_nonneg_left P.mass_sum (by have := growth_pos T (-8*nu ξ); unfold z; positivity))) ?_
  have he : 3*(1+T) ≤ growth T (nu ξ) := le_trans (by linarith [s.time]) s.reserve
  unfold z
  rw [show 3*growth T (-8*nu ξ)*growth T (nu ξ)*(1+T) =
    3*(1+T)*(growth T (-8*nu ξ)*growth T (nu ξ)) by ring]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right he
    (mul_pos (growth_pos ..) hz).le)) ?_
  simp only [growth_mul]
  exact s.add (by unfold nu at *; linarith) (by linarith)

end Tiling


end

end Paper
end PierceResidues
