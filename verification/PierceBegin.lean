module

public import PierceJointCost

/-!
# The positive bound for the first stages of a centered restart
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {i k : ℕ} {q : ℕ → ℂ}

theorem pow_inside {m k C : ℕ} (hc : 0 < C) (hm : m ≤ k) (hb : C^k ≤ B) : C^m ≤ B :=
  (Nat.pow_le_pow_right hc hm).trans hb

theorem pow_positive {k C : ℕ} (hc : 0 < C) (hb : C^k ≤ B) : 1 ≤ B :=
  (Nat.one_le_pow _ _ hc).trans hb

namespace Window

variable (U W : Window ξ T) (h : U.C = W.A) (ω : Weight N)

theorem origin_cost (s : OrderScale N ξ T) (hn : 0 < n) (hd : n ∣ N)
    (hb : log B ≤ T^50) (ht : W.C^i ≤ B) (hi : (i:ℝ) ≤ T^20) :
    W.sizeAt ω (initialState hn B) i ≤ poly T 5.06 := by
  have he := W.point_run ω s hn hd hb (initial_support hn _) (by rwa [one_mul]) hi
    (initial_range hn _)
  rwa [uniform_single hn (pow_positive (W.pos.trans_le W.order) ht),mul_one] at he

theorem start_estimate (s : OrderScale N ξ T) (hn : 0 < n) (hd : n ∣ N)
    (hb : log B ≤ T^50) (ht : U.C^k ≤ B) (hk : (k:ℝ) ≤ T^20) (hu : U.tint q) :
    volume (U.prefixState ω q hn B k) ≤ poly T 5.06 :=
  (U.batch_size ω hu _ _).trans (U.origin_cost ω s hn hd hb ht hk)

theorem reset_cost (s : OrderScale N ξ T) (hn : 0 < n) (hd : n ∣ N)
    (hb : log B ≤ T^50) (ht : W.C^i ≤ B) (hi : (i:ℝ) ≤ T^20)
    (hq : ∀ a, ‖q a‖ ≤ 1) (k : ℕ) :
    W.sizeAt ω (resetState (U.prefixState ω q hn B k)) i ≤ poly T 5.06 := by
  let F := U.prefixState ω q hn B k
  refine (W.point_run ω s hn hd hb (Q := 1) (f := resetState F)
    (fun r => (uniform_support _ _).smul _) (by rwa [one_mul]) hi
    (fun r => (uniform_range _).smul _)).trans ?_
  exact mul_le_of_le_one_right (poly_pos ..).le
    (batch_reset hn U.pos U.order ω hq _ (pow_positive (W.pos.trans_le W.order) ht))

include h in
theorem first_stages (s : OrderScale N ξ T) (hn : 0 < n) (hd : n ∣ N)
    (hb : log B ≤ T^50) (ht : W.C^(k+i) ≤ B) (hi : (↑(k+i:ℕ):ℝ) ≤ T^20)
    (hq : ∀ a, ‖q a‖ ≤ 1) (hw : W.tint q) :
    W.sizeAt ω (centered (U.prefixState ω q hn B k)) i ≤ 2*poly T 5.06 := by
  have hc := W.pos.trans_le W.order
  rw [sizeAt,centered_eq,frame_sub,two_mul]
  refine (budget_sub ..).trans (add_le_add ?_ (U.reset_cost W ω s hn hd hb
    (pow_inside hc (Nat.le_add_left ..) ht)
    ((Nat.cast_le.mpr (Nat.le_add_left ..)).trans hi) hq _))
  refine le_trans ?_ ((U.joined W h).origin_cost (trivialWeight N) s hn hd hb ht hi)
  exact sum_le_sum fun _ _ => U.joined_row W h ω hq hw hn ht _ _

theorem short_restart (s : OrderScale N ξ T) {j : ℕ} (hj : j ≤ 4) :
    2 * poly T 5.06 ≤ poly T 5.59 * (3/4:ℝ)^j := by
  have h1 : 8 * poly T 5.06 ≤ poly T 5.59 := by
    refine (mul_le_mul_of_nonneg_right (s.cst (by norm_num)) (poly_pos ..).le).trans ?_
    rw [poly_mul]
    exact (poly_le s.largeT).mpr (by norm_num)
  refine le_trans ?_ (mul_le_mul h1 (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj)
    (by norm_num) (poly_pos ..).le)
  linarith [poly_pos T 5.06]

end Window


end

end Paper
end PierceResidues
