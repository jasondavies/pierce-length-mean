module

public import PierceHead

/-!
# The prefix estimate on all scales up to the first junction
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


variable {t : ℝ} {F : Toll} {i : ℕ}

/-- Bounds with a common budget, at a prefix boundary. -/
def Buffered (N D n B Y : ℕ) (ξ t : ℝ) (F : Toll) :=
  Controlled N D n B Y t F ∧
  expense (nu ξ) n 1 Y F ≤ exp (0.0000001*nu ξ*(t+log Y))

namespace Head

variable (h : Head N D ξ t)
include h

theorem start (n B : ℕ) (hR : 0 < R) (he : log R ≤ poly t 0.1) :
    Buffered N D n B R ξ t (seedCost R) := by
  have hu : nu ξ ≤ 1 := by unfold nu; linarith [h.sizes.1,h.sizes.2,h.small]
  exact ⟨seed_controlled N D n B t hR,(bottom_expense hR hu n).trans (exp_le_exp.mpr
    ((h.floor_cost he).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (log_natCast_nonneg R)) (by have := nu_pos h.toTiny; positivity))))⟩

theorem extend (P : Tiling D ξ T A Y) (hn : 0 < n) (hd : n ∣ N) (hc : log C = t)
    (hs : poly t 0.1 ≤ T) (ha : log A ≤ 0.92*T) (hy : log Y = T)
    (hf : Buffered N D n (spaceSize 1 C) A ξ t F) :
    Buffered N D n (spaceSize 1 C) Y ξ t (joinToll A F P.toll) := by
  have s := h.bins T hs
  refine ⟨hf.1.extend P s.toOrderScale hd (h.conductors hs hc) (h.counts hs) ha hy,?_⟩
  have hn' := nu_pos h.toTiny
  have hr : ∑ J ∈ P.bins, J.rareWeight N (growth T (nu ξ)) ≤ 1 := by
    refine (P.total_rare s).trans ?_
    rw [← growth_zero T,growth_le s.time]
    linarith
  refine le_trans (expense_joint Nat.zero_lt_one P.pos P.order
    (fun _ hu _ hv => join_value F P.toll n hu hv) hf.2
    (fun u _ => P.toll_expense (after_pos hn u) ((after_dvd n u).trans hd))) ?_
  rw [exp_le_exp,hy]
  have h0 := h.cost.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  linarith [mul_le_mul_of_nonneg_left ha hn'.le]

theorem full_prefix (hn : 0 < n) (hd : n ∣ N) (hc : log C = t) (i : ℕ) :
    ∃ F, Buffered N D n (spaceSize 1 C) (D^i) ξ t F := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hs : poly t 0.1 ≤ level D i
    · obtain ⟨a,hi,ha,hb⟩ := h.next hs
      obtain ⟨F,hF⟩ := ih a hi
      obtain ⟨P⟩ := tile_cells (h.bins _ hs).toScale h.base hi.le
        (ha.trans (level_eq D a).ge) (level_eq D i).le
      exact ⟨_,h.extend P hn hd hc hs ((level_eq D a).le.trans hb) (level_eq D i) hF⟩
    exact ⟨_,h.start n _ (Nat.one_le_pow _ _ (by have := h.base; omega))
      ((level_eq D i).le.trans (not_le.mp hs).le)⟩

theorem prefix_tail (hY : log Y ≤ t)
    (hf : Buffered N D n B Y ξ t F) :
    prob 1 Y (fun u => ¬under F (0.000001*t) n u) ≤ growth t (-0.0000008 * nu ξ) := by
  have hp := nu_pos h.toTiny
  refine (expense_tail (E := 0.000001*t) hp hf.2).trans ?_
  rw [growth,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hY hp.le]

end Head


end

end Paper
end PierceResidues
