module

public import PierceDistinctBins

/-!
# The full norm of an unrestricted digit, also after cutting off the output
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable (F : ∀ d, Row d)

/-- Add zero rows so that the output of a single digit fits without truncation. -/
def packRows (B C : ℕ) : Space C :=
  vector C fun i => if i.1 ≤ B then F i.1 i.2 else 0

theorem pack_eq (hd : 0 < d) (hb : d ≤ B) (hc : B ≤ C) :
    row (packRows F B C) d = F d := by
  funext x
  rw [packRows,row_vector _ hd (hb.trans hc),ite_eq_left hb]

theorem pack_supported (B C : ℕ) : Supports 1 B (packRows F B C) := by
  intro i hi
  refine ⟨?_,Nat.coprime_one_right _⟩
  by_contra h
  apply hi
  unfold entry packRows
  split
  · rw [vector_apply,ite_eq_right h]
  · rfl

theorem pack_energy (h : B ≤ C) :
    ‖packRows F B C‖^2 = ∑ d ∈ Icc 1 B, powerRow (F d) := by
  rw [← power_total]
  refine Eq.trans (sum_subset (Icc_subset_Icc le_rfl h) (fun d hd he => ?_)).symm ?_
  · have hb : ¬d ≤ B := fun hs => he (mem_Icc.mpr ⟨(mem_Icc.mp hd).1,hs⟩)
    have hw : row (packRows F B C) d = 0 := by
      funext x
      rw [packRows,row_vector _ (mem_Icc.mp hd).1 (mem_Icc.mp hd).2,ite_eq_right hb]
      rfl
    rw [hw,powerRow_zero]
  exact sum_congr rfl fun d hd => by
    rw [pack_eq F (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 h]

theorem unrestricted_row (a : ℕ) (f : Space B) (hd : 0 < d) (hb : d ≤ B) :
    row (push B 1 a f) d = kick a d (row f (source a d)) := by
  rw [push,transport_row _ _ _ hd hb]
  have he : permitted 1 a d := by simp [permitted,period,denominator]
  rw [multiplier,ite_eq_left he,one_smul]

/-- The squared norm of any restricted output is at most a times the
input squared norm. There is no divisor-function loss in this estimate. -/
theorem kick_total (ha : 0 < a) (B : ℕ) :
    ∑ d ∈ Icc 1 B, powerRow (kick a d (F (source a d))) ≤
      a * ∑ m ∈ Icc 1 B, powerRow (F m) := by
  have hb := Nat.le_mul_of_pos_right B ha
  have he := push_norm_sq (by decide : 0 < 1) ha le_rfl (pack_supported F B (B*a))
  rw [Nat.gcd_one_left,Nat.cast_one,mul_one,pack_energy F hb,mul_comm _ (a:ℝ)] at he
  rw [← he,← power_total]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hb)
    (fun _ _ _ => powerRow_nonneg _))
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hp,hq⟩ := mem_Icc.mp hd
  rw [unrestricted_row _ _ hp (hq.trans hb),pack_eq F (source_pos _ hp)
    ((source_le ..).trans hq) hb]

end

end Paper
end PierceResidues
