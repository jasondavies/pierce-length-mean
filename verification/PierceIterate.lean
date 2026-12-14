module

public import PierceTotalFee

/-!
# Applying the common ending estimate with the actual divisor transitions
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B j X : ℕ} {ξ T σ M b : ℝ}

variable {Z : ℝ} {o k : ℕ} {f : Div n → Space B}

variable {Q L : ℕ}

namespace Window

variable (W : Window ξ T) (ω : Weight N)

def bill (f : Div n → Space B) (o : ℕ) : ℕ → Div n → ℝ
  | 0 => fun r => peak W.C (W.frame ω f (o+3) r)
  | j+1 => W.fee ω (W.frame ω f (o+j+2))

theorem bill_pos (f : Div n → Space B) (o j : ℕ) (r : Div n) : 0 ≤ W.bill ω f o j r := by
  cases j with
  | zero => exact peak_pos ..
  | succ j => exact W.fee_nonneg ..

theorem bill_init (f : Div n → Space B) (o R : ℕ) (c : Div n → ℝ) :
    ‖dotState (W.frame ω f (o+3)) R c‖ ≤ ∑ r, W.bill ω f o 0 r * |c r| := by
  refine (norm_sum_le ..).trans (sum_le_sum fun r _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (W.frame_peak ..) (abs_nonneg _)

theorem bill_step (hn : 0 < n) (s : Scale ξ T) (hb : log B ≤ T^50)
    (hf : ∀ r, Supports (residual r) Q (f r)) (ht : Q*W.C^(o+j+4) ≤ B)
    (R : ℕ) (c : Div n → ℝ) :
    ‖dotState (W.frame ω f (o+(j+1)+3)) R c‖ ≤
      (∑ r, W.bill ω f o (j+1) r * |c r|) +
      rms (averageWeight (digitWeight W.start R)) (fun q : Fin W.C × Fin n =>
        ‖dotState (W.frame ω f (o+j+3)) (W.start q.1)
          (fun r => accepted (keepFactor ξ T) q r * c (newIndex q.1 r))‖) := by
  rw [show o+(j+1)+3 = o+j+4 by omega]
  refine W.recurrence ω (W.frame ω f (o+j+2)) hn s hb
    (W.advance_support ω W.plus (W.frame_support ω hf _)) ?_ R c
  simpa only [pow_succ,← mul_assoc] using ht

theorem upper_order (s : OrderScale N ξ T) (hn : 0 < n) (hd : n ∣ N)
    (h : Start ξ T σ o f Z) (hb : log B ≤ T^50)
    (hf : ∀ r, Supports (residual r) Q (f r)) (ht : Q*W.C^(o+L+3) ≤ B)
    (hj : (↑(o+L+3:ℕ):ℝ) ≤ T^20) (hm : poly T 4.54*Z ≤ M)
    (hi : ∀ i ≤ o+3, W.sizeAt ω f i ≤ M) :
    W.sizeAt ω f (o+L+3) ≤ 128 * poly T 0.51 * M * σ^(L+3) := by
  let D := fun j R c => ‖dotState (W.frame ω f (o+j+3)) R c‖
  let R := fun j t => maximizing W.C (W.frame ω f (o+j+3) t)
  rw [Nat.add_assoc o L 3]
  refine Fourier.ordered_decay hn W.start (fun i _ => W.start_le i) (keepFactor ξ T)
    D (W.bill ω f o) L (fun _ _ _ => norm_nonneg _) (W.bill_pos ω f o) (W.bill_init ω f o)
    ?_ R (fun i => W.sizeAt ω f (o+i)) ?_ _ σ _ M (s.ending_factor hd W)
    (poly_one s.largeT.le (by norm_num)) h.rate (growth_pos ..).le
    ((mul_nonneg (poly_pos ..).le h.pos).trans hm) s.absorb_error
    (fun i h => hi _ (by omega)) (hi _ le_rfl) ?_
  · intro j hj R c
    refine W.bill_step ω hn s.toScale hb hf ?_ R c
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (W.pos.trans_le W.order) (by omega))) ht
  · intro j _
    simp only [D,R,dotState_atom,← Nat.add_assoc]
    rfl
  · intro i hi
    simp only [← Nat.add_assoc,bill]
    exact W.iter_price ω s hd h hb ((Nat.cast_le.mpr (by omega)).trans hj) hm

end Window


end

end Paper
end PierceResidues
