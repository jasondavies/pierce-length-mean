module

public import PierceSplitRun

/-!
# Pairs of successive removed divisors
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B j X : ℕ} {ξ T σ M b : ℝ}

def arrives (ξ T : ℝ) (r : Div n) := univ.filter fun e : Edge n ξ T => e.dst = r

abbrev Steps (n : ℕ) (ξ T : ℝ) := Σ e : Edge n ξ T, ↥(arrives ξ T e.src)

namespace Steps

variable (i : Steps n ξ T)
def last := i.1
def prev := i.2.val
def src := i.prev.src
def dst := i.last.dst
theorem link : i.prev.dst = i.last.src := (mem_filter.mp i.2.prop).2

end Steps

theorem steps_sum {A : Type*} [AddCommMonoid A] (f : Edge n ξ T → Edge n ξ T → A) :
    ∑ i : Steps n ξ T, f i.last i.prev =
      ∑ e : Edge n ξ T, ∑ t ∈ arrives ξ T e.src, f e t := by
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun e _ => sum_coe_sort (arrives ξ T e.src) (f e)

theorem steps_cost {u : Div n → ℝ} (hu : ∀ r, 0 ≤ u r) :
    ∑ i : Steps n ξ T, u i.src ≤ growth T (2*rho ξ) * ∑ r, u r := by
  let v := Fourier.charge (Edge.dst (n := n) (ξ := ξ) (T := T)) fun e => u e.src
  have hv : ∀ r, 0 ≤ v r := fun _ => sum_nonneg fun _ _ => hu _
  unfold Steps.src
  rw [steps_sum (fun _ e => u e.src)]
  refine (edge_count (T := T) (ξ := ξ) hv).trans ?_
  unfold v
  rw [Fourier.charge_total]
  refine (mul_le_mul_of_nonneg_left (edge_count hu) (growth_pos ..).le).trans ?_
  rw [← mul_assoc,growth_mul,two_mul]

namespace Window

variable (W : Window ξ T) (ω : Weight N) (e : Edge n ξ T) (p : Mode)

variable {ι : Type*}

theorem move_over (S : Finset ι) (F : ι → ℕ → Space B) (R : ℕ) :
    W.move ω e p R (fun r => ∑ i ∈ S, F i r) = ∑ i ∈ S, W.move ω e p R (F i) := by
  simp only [move,map_sum,smul_sum]
  rw [sum_comm]

theorem high_total (s : MomentScale ξ T) (hb : log B ≤ T^50) (F : States n B) :
    budget W.C (W.advance ω W.afterHigh (W.advance ω whole F)) ≤
      growth T (-0.000000024) * budget W.C F := by
  let w := fun e : Edge n ξ T => ∑ f ∈ arrives ξ T e.src,
    growth T (-0.000000025) * peak W.C (F f.src)
  refine (W.outcome ω W.afterHigh (w := w) ?_).trans ?_
  · intro e R
    change ‖W.move ω e W.afterHigh R
      (fun r => ∑ f ∈ arrives ξ T e.src, W.move ω f whole r (F f.src))‖ ≤ _
    rw [W.move_over ω e W.afterHigh _ (fun f r => W.move ω f whole r (F f.src))]
    exact (norm_sum_le ..).trans (sum_le_sum fun f _ => W.high_pair ω e s hb f _ R)
  unfold w
  rw [← steps_sum (fun _ f => growth T (-0.000000025) * peak W.C (F f.src)),← mul_sum]
  refine (mul_le_mul_of_nonneg_left (steps_cost (ξ := ξ) (T := T)
    (fun r => peak_pos W.C (F r))) (growth_pos ..).le).trans ?_
  rw [← mul_assoc,growth_mul]
  exact mul_le_mul_of_nonneg_right ((growth_le s.time).mpr (by linarith [s.small,s.sizes.2]))
    (budget_pos ..)

end Window


end

end Paper
end PierceResidues
