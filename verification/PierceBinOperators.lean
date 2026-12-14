module

public import PierceRationalPhase

/-!
# Ordered bin averages with arbitrary conductor block multipliers
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

/-- Bin and digit scalars may be complex and may vanish. For a
fixed digit and output conductor, the input conductor is determined. -/
structure Blocks where
  scalar : ℕ → ℕ → ℂ
  bound : ∀ a d, ‖scalar a d‖ ≤ 1

namespace Blocks

variable (c : Blocks) (p : Mode)

def select (a d : ℕ) := if p a d then c.scalar a d else 0

theorem selected (a d : ℕ) (h : c.select p a d ≠ 0) : p a d :=
  by_contra fun he => h (ite_eq_right he)

theorem select_le (a d : ℕ) : ‖c.select p a d‖ ≤ 1 := by
  unfold select
  split
  · exact c.bound _ _
  · simp

theorem fits (J : Slot ξ T) : J.packet.fits (J.weighted (c.select p)) :=
  fun a _ d => J.weighted_norm (c.select_le p a d)

end Blocks

namespace Window

variable (W : Window ξ T) (c : Blocks) (p : Mode) (F : ℕ → Space B)

def average (R : ℕ) :=
  ∑ J ∈ W.ready R, W.coeff R J • J.packet.op B (J.weighted (c.select p)) (F J.Y)

def digitScalar (R a d : ℕ) := W.pulse R a * c.select p a d

def digitRow (R a d : ℕ) :=
  W.digitScalar c p R a d • kick a d (row (F (W.start a)) (source a d))

/-- This is equation (3.9) in conductor coordinates. -/
theorem average_row (R : ℕ) (hd : 0 < d) (hb : d ≤ B) :
    row (W.average c p F R) d = ∑ a ∈ W.useAt R, W.digitRow c p F R a d := by
  have hh : (W.ready R : Set (Slot ξ T)).PairwiseDisjoint (fun J => J.packet.digits) :=
    fun _ hj _ hk hn => (W.disjoint R hj hk hn).mono (filter_subset ..) (filter_subset ..)
  rw [useAt,sum_biUnion hh,average]
  funext x
  rw [row_sum,Finset.sum_apply]
  refine sum_congr rfl fun J hj => ?_
  rw [row_smul,J.packet.op_row _ _ hd hb,Finset.sum_apply,Finset.sum_apply,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [digitRow,W.start_eq (mem_filter.mp hj).1 (mem_filter.mp ha).1,digitScalar,
    ← W.coeff_eq hj ha,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,Slot.weighted]
  ring

theorem average_bound (s : Scale ξ T) (hb : log B ≤ T^50) (R : ℕ) :
    ‖W.average c p F R‖ ≤ growth T (30*ξ) * peak W.C F := by
  refine (W.blend R).vector (mul_nonneg (growth_pos ..).le (peak_pos ..)) fun J hj => ?_
  exact (J.packet.basic s hb (c.fits p J) _).trans
    (mul_le_mul_of_nonneg_left (peak_bound _ (W.below hj)) (growth_pos ..).le)

def averagePart (R d g : ℕ) : Row d :=
  ∑ J ∈ W.ready R, W.coeff R J • J.packet.parts (J.weighted (c.select p)) (F J.Y) d g

theorem average_parts (R : ℕ) (hd : 0 < d) (hb : d ≤ B) :
    ∑ g ∈ Packet.channels (ξ := ξ) (T := T) d, W.averagePart c p F R d g =
      row (W.average c p F R) d := by
  unfold average averagePart
  rw [sum_comm]
  funext x
  rw [row_sum,Finset.sum_apply]
  exact sum_congr rfl fun J _ => by
    rw [← smul_sum,J.packet.parts_sum _ _ hd hb,row_smul,Pi.smul_apply,smul_eq_mul]

theorem average_energy (s : Scale ξ T) (R : ℕ) :
    ∑ d ∈ Icc 1 B, ∑ g ∈ Packet.channels (ξ := ξ) (T := T) d,
      powerRow (W.averagePart c p F R d g) ≤ growth T (5*gamma ξ) * (peak W.C F)^2 := by
  refine le_trans (sum_le_sum fun _ _ => sum_le_sum fun _ _ => (W.blend R).row_bound _) ?_
  simp_rw [sum_comm (t := W.ready R),← mul_sum]
  refine (W.blend R).sum_bound (mul_nonneg (growth_pos ..).le (sq_nonneg _)) fun J hj => ?_
  exact (J.packet.parts_energy s (c.fits p J) _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (peak_bound _ (W.below hj)) 2) (growth_pos ..).le)

end Window

end

end Paper
end PierceResidues
