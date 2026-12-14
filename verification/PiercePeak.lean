module

public import PierceExit

/-!
# Separate cutoff maxima for each divisor
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B j X : ℕ} {ξ T σ M b : ℝ}

variable {ι : Type*} {C : ℕ} {F G : States n B}

def maximizing (C : ℕ) (f : ℕ → Space B) : ℕ :=
  (exists_max_image (range (C+1)) (fun r => ‖f r‖) (nonempty_range_iff.mpr (by omega))).choose

def peak (C : ℕ) (f : ℕ → Space B) := ‖f (maximizing C f)‖
def budget (C : ℕ) (F : States n B) := ∑ r, peak C (F r)

theorem maximizing_le (C : ℕ) (f : ℕ → Space B) : maximizing C f ≤ C :=
  Nat.le_of_lt_succ (mem_range.mp ((exists_max_image (range (C+1))
    (fun r => ‖f r‖) (nonempty_range_iff.mpr (by omega))).choose_spec.1))

theorem peak_bound (f : ℕ → Space B) (hr : R ≤ C) : ‖f R‖ ≤ peak C f :=
  (exists_max_image (range (C+1)) (fun r => ‖f r‖)
    (nonempty_range_iff.mpr (by omega))).choose_spec.2 _ (mem_range.mpr (Nat.lt_succ_of_le hr))

theorem peak_pos (C : ℕ) (f : ℕ → Space B) : 0 ≤ peak C f := norm_nonneg _

theorem budget_pos (C : ℕ) (F : States n B) : 0 ≤ budget C F :=
  sum_nonneg fun _ _ => peak_pos _ _

theorem budget_bound {w : Div n → ℝ} (hf : ∀ r R, ‖F r R‖ ≤ w r) :
    budget C F ≤ ∑ r, w r := sum_le_sum fun r _ => hf r _

theorem budget_add (C : ℕ) (F G : States n B) :
    budget C (F+G) ≤ budget C F + budget C G := by
  rw [budget,budget,budget,← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  let i := maximizing C ((F+G) r)
  have hi : i ≤ C := maximizing_le ..
  exact (norm_add_le (F r i) (G r i)).trans
    (add_le_add (peak_bound _ hi) (peak_bound _ hi))

theorem budget_sub (C : ℕ) (F G : States n B) :
    budget C (F-G) ≤ budget C F + budget C G := by
  rw [budget,budget,budget,← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  let i := maximizing C ((F-G) r)
  have hi : i ≤ C := maximizing_le ..
  exact (norm_sub_le (F r i) (G r i)).trans
    (add_le_add (peak_bound _ hi) (peak_bound _ hi))

theorem Blend.vector {s : Finset ι} {z : ι → ℂ} (h : Blend s z)
    {f : ι → Space B} (hm : 0 ≤ M) (hf : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖∑ i ∈ s, z i • f i‖ ≤ M := by
  refine (norm_sum_le ..).trans ?_
  simp only [norm_smul]
  exact h.sum_bound hm hf

namespace Window

variable (W : Window ξ T) (ω : Weight N) (e : Edge n ξ T) (p : Mode)

theorem below {J : Slot ξ T} (hj : J ∈ W.ready R) : J.Y ≤ W.C :=
  J.order.le.trans (W.inside _ (mem_filter.mp hj).1).2

theorem output_base (f : Div n → Space B) :
    budget W.C (W.frame ω f 0) ≤ volume f := by
  refine budget_bound (w := fun r => ‖f r‖) ?_
  intro r R
  rw [frame,norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (W.init_bound R)

theorem move_basic (s : Scale ξ T) (hb : log B ≤ T^50) (F : ℕ → Space B) (R : ℕ) :
    ‖W.move ω e p R F‖ ≤ growth T (30*ξ) * peak W.C F := by
  refine (W.blend _).vector (mul_nonneg (growth_pos ..).le (peak_pos ..)) fun J hj => ?_
  exact (J.packet.basic s hb (e.fits ω p J) _).trans
    (mul_le_mul_of_nonneg_left (peak_bound _ (W.below hj)) (growth_pos ..).le)

theorem move_tight (s : Scale ξ T) {F : ℕ → Space B}
    (hf : ∀ r, bounded (3*T) (F r)) (R : ℕ) :
    ‖W.move ω e p R F‖ ≤ growth T (3*gamma ξ) * peak W.C F := by
  refine (W.blend _).vector (mul_nonneg (growth_pos ..).le (peak_pos ..)) fun J hj => ?_
  exact (J.packet.tight s (e.fits ω p J) (hf _)).trans
    (mul_le_mul_of_nonneg_left (peak_bound _ (W.below hj)) (growth_pos ..).le)

theorem outcome {F : States n B} {w : Edge n ξ T → ℝ}
    (hf : ∀ e R, ‖W.move ω e p R (F e.src)‖ ≤ w e) :
    budget W.C (W.advance ω p F) ≤ ∑ e, w e := by
  rw [← Fourier.charge_total Edge.dst w]
  exact budget_bound fun r R => (norm_sum_le ..).trans (sum_le_sum fun e _ => hf e R)

theorem advance_basic (s : Scale ξ T) (hb : log B ≤ T^50) (F : States n B) :
    budget W.C (W.advance ω p F) ≤ growth T (31*ξ) * budget W.C F := by
  refine (W.outcome ω p (F := F) (fun e R => W.move_basic ω e p s hb _ R)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (edge_count (fun r => peak_pos W.C (F r)))
    (growth_pos ..).le).trans ?_
  rw [← mul_assoc,growth_mul]
  exact mul_le_mul_of_nonneg_right ((growth_le s.time).mpr (by linarith [s.sizes.2]))
    (budget_pos ..)

theorem advance_tight (s : Scale ξ T) {F : States n B}
    (hf : ∀ r R, bounded (3*T) (F r R)) :
    budget W.C (W.advance ω p F) ≤ growth T (2*rho ξ) * budget W.C F := by
  refine (W.outcome ω p (F := F) (fun e R => W.move_tight ω e p s (hf _) R)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (edge_count (fun r => peak_pos W.C (F r)))
    (growth_pos ..).le).trans ?_
  rw [← mul_assoc,growth_mul]
  exact mul_le_mul_of_nonneg_right ((growth_le s.time).mpr (by linarith [s.gamma_le,s.rho_pos]))
    (budget_pos ..)

end Window


end

end Paper
end PierceResidues
