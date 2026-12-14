module

public import PierceBegin

/-!
# The ordered estimate after centering a preceding interval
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

namespace Window

variable (U W : Window ξ T) (h : U.C = W.A) (ω : Weight N)

include h in
theorem centered_run (s : OrderScale N ξ T) (hn : 0 < n) (hd : n ∣ N)
    (hb : log B ≤ T^50) (ht : W.C^(k+j) ≤ B) (hi : (↑(k+j:ℕ):ℝ) ≤ T^20)
    (hq : ∀ a, ‖q a‖ ≤ 1) (hu : U.tint q) (hw : W.tint q) :
    W.sizeAt ω (centered (U.prefixState ω q hn B k)) j ≤
      poly T 5.59 * (3/4:ℝ)^j := by
  by_cases hj : j ≤ 4
  · exact (U.first_stages W h ω s hn hd hb ht hi hq hw).trans (short_restart s hj)
  have hc := W.pos.trans_le W.order
  have hm := pow_positive hc ht
  have ht' := pow_inside hc (Nat.le_add_right ..) ht
  have hv := U.start_estimate ω s hn hd hb
    ((Nat.pow_le_pow_left (h.le.trans W.order) k).trans ht')
    ((Nat.cast_le.mpr (Nat.le_add_right ..)).trans hi) hu
  have h0 := batch_start s hn U.pos U.order ω hq _ hm hv
  refine W.restart_run ω s hn hd hb (Q := W.C^k) ?_ (by rwa [← pow_add])
    ((Nat.cast_le.mpr (Nat.le_add_left ..)).trans hi) h0 ?_
  · intro r
    have he := batch_support hn U.pos ω (U.chosen U.C k) q (Q := W.C^k)
      (fun _ h' hh => (U.chosen_prod h' le_rfl hh).trans
        (Nat.pow_le_pow_left (h.le.trans W.order) _)) B r
    exact he.centered (Nat.one_le_pow _ _ hc)
  · intro i hi'
    have hl : k+i ≤ k+j := by omega
    exact U.first_stages W h ω s hn hd hb (pow_inside hc hl ht)
      ((Nat.cast_le.mpr hl).trans hi) hq hw

include h in
theorem centered_batch (s : OrderScale N ξ T) (hn : 0 < n) (hd : n ∣ N)
    (hb : log B ≤ T^50) (ht : W.C^(k+j) ≤ B) (hi : (↑(k+j:ℕ):ℝ) ≤ T^20)
    (hq : ∀ a, ‖q a‖ ≤ 1) (hu : U.tint q) (hw : W.tint q) :
    volume (batch n B q ω W.A W.C (W.chosen W.C j)
      (centered (U.prefixState ω q hn B k))) ≤ poly T 5.59 * (3/4:ℝ)^j :=
  (W.batch_size ω hw _ _).trans (U.centered_run W h ω s hn hd hb ht hi hq hu hw)

theorem general_batch (s : OrderScale N ξ T) (hn : 0 < n) (hd : n ∣ N)
    {f : Bundle n B} (hs : 3/4 ≤ σ) (hm : σ ≤ 1) (h : ∀ r, speed σ (f r))
    (hb : log B ≤ T^50) (hf : ∀ r, Supports (residual r) Q (f r))
    (ht : Q*W.C^j ≤ B) (hj : (j:ℝ) ≤ T^20) (hw : W.tint q) :
    volume (batch n B q ω W.A W.C (W.chosen W.C j) f) ≤
      growth T (100*ξ) * volume f * σ^j :=
  (W.batch_size ω hw _ _).trans (W.general_run ω s hn hd hs hm h hb hf ht hj)

end Window


end

end Paper
end PierceResidues
