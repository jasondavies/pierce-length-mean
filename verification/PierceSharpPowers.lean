module

public import PierceSharpIteration

/-!
# The two polynomial prefactors before rounding in Proposition 4.1
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {f : Div n → Space B} {o k L : ℕ} {Z ε : ℝ}

namespace Window

variable (U W : Window ξ T) (ω : Weight N)

theorem sharp_order (s : OrderScale N ξ T) (hn : 0 < n) (hd : n ∣ N)
    (h : Start ξ T σ o f Z) (ho : o ≤ 1) (hb : log B ≤ T^50)
    (hf : ∀ r, Supports (residual r) Q (f r)) (ht : Q*W.C^j ≤ B)
    (hj : (j:ℝ) ≤ T^20) (hm : leadingCost N T*Z ≤ M)
    (hi : ∀ i ≤ o+3, W.sizeAt ω f i ≤ M) (he : endingSize N T ≤ poly T 0.51) :
    W.sizeAt ω f j ≤ 256 * endingSize N T * M * σ^j := by
  have hp := h.nonneg
  have hm' := (mul_nonneg (zero_le_one.trans (leading_pos ..)) h.pos).trans hm
  have ht' := ending_pos s.number s.largeT.le
  have hy : 0 ≤ endingSize N T := by linarith
  by_cases hv : j ≤ o+3
  · refine (hi j hv).trans ?_
    have hy' : (1:ℝ) ≤ 256 * endingSize N T * σ^j := by
      refine le_trans (b := 256*(3/4:ℝ)^4) (by norm_num) ?_
      exact mul_le_mul (le_mul_of_one_le_right (by norm_num) ht')
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by omega : j ≤ 4)).trans (pow_le_pow_left₀ (by norm_num) h.rate _)) (by norm_num)
        (by positivity)
    rw [mul_right_comm]
    exact le_mul_of_one_le_left hm' hy'
  obtain ⟨L,e⟩ : ∃ L, j = o+L+3 := ⟨j-(o+3),by omega⟩
  subst j
  refine (W.sharp_iteration ω s hn hd h hb hf ht hj hm hi he).trans ?_
  have h0 : 128*endingSize N T ≤ 256*endingSize N T*σ^o := by
    have h1 := pow_le_pow_of_le_one hp h.max ho
    rw [pow_one] at h1
    linarith only [mul_le_mul_of_nonneg_left (h.rate.trans h1) hy,hy]
  rw [Nat.add_assoc,pow_add σ o,← mul_assoc,mul_right_comm (256 * endingSize N T) M (σ^o)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h0 hm') (pow_nonneg hp _)

theorem sharp_point (s : OrderScale N ξ T) (hn : 0 < n) (hd : n ∣ N)
    (hb : log B ≤ T^50) (hf : ∀ r, Supports (residual r) Q (f r))
    (ht : Q*W.C^j ≤ B) (hj : (j:ℝ) ≤ T^20) (hl : ∀ r, bounded 0 (f r))
    (he : endingSize N T ≤ poly T 0.51) :
    W.sizeAt ω f j ≤ 256 * endingSize N T * leadingCost N T * volume f := by
  have h := Start.simple s.toScale (by norm_num : (3:ℝ)/4 ≤ 1) le_rfl
    (fun r => (Or.inl rfl : speed 1 (f r)))
  rw [mul_assoc _ (leadingCost ..)]
  simpa only [one_pow,mul_one] using W.sharp_order ω s hn hd h (by decide) hb hf ht hj le_rfl
    (fun i hi => (W.cost_zero ω hd s.number s.largeT.le hl hi).trans
      (mul_le_mul_of_nonneg_right (leading_initial ..) (volume_pos _))) he

theorem sharp_restart (h : U.C = W.A) (s : OrderScale N ξ T) (hn : 0 < n) (hd : n ∣ N)
    (hb : log B ≤ T^50) (ht : W.C^(k+j) ≤ B) (hi : (↑(k+j:ℕ):ℝ) ≤ T^20)
    (he : endingSize N T ≤ poly T 0.51) (hp : leadingCost N T ≤ poly T 5.06) :
    W.sizeAt ω (centered (U.preceding ω hn B k)) j ≤
      512 * endingSize N T * poly T 5.06 * (3/4:ℝ)^j := by
  obtain ⟨q,hq,hu,hw⟩ := U.tint_both W h
  rw [preceding,U.frame_end ω hu]
  have hy := ending_pos s.number s.largeT.le
  by_cases hj : j ≤ 4
  · refine (U.first_stages W h ω s hn hd hb ht hi hq hw).trans ?_
    rw [mul_right_comm _ (poly ..)]
    refine mul_le_mul_of_nonneg_right ?_ (poly_pos ..).le
    exact (show (2:ℝ) ≤ 512*(3/4:ℝ)^4 by norm_num).trans (mul_le_mul
      (le_mul_of_one_le_right (by norm_num) hy)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj) (by norm_num) (by linarith))
  have hc := W.pos.trans_le W.order
  have hm := pow_positive hc ht
  have ht' := pow_inside hc (Nat.le_add_right ..) ht
  have hv := U.start_estimate ω s hn hd hb
    ((Nat.pow_le_pow_left (h.le.trans W.order) k).trans ht')
    ((Nat.cast_le.mpr (Nat.le_add_right ..)).trans hi) hu
  have h0 := batch_start s hn U.pos U.order ω hq _ hm hv
  refine (W.sharp_order ω s hn hd h0 le_rfl hb (Q := W.C^k) ?_ (by rwa [← pow_add])
    ((Nat.cast_le.mpr (Nat.le_add_left ..)).trans hi) (M := 2*poly T 5.06) ?_ ?_ he).trans ?_
  · intro r
    have he := batch_support hn U.pos ω (U.chosen U.C k) q (Q := W.C^k)
      (fun _ h' hh => (U.chosen_prod h' le_rfl hh).trans
        (Nat.pow_le_pow_left (h.le.trans W.order) _)) B r
    exact he.centered (Nat.one_le_pow _ _ hc)
  · rw [mul_one]
    linarith [poly_pos T 5.06]
  · intro i hi'
    have hl : k+i ≤ k+j := by omega
    exact U.first_stages W h ω s hn hd hb (pow_inside hc hl ht)
      ((Nat.cast_le.mpr hl).trans hi) hq hw
  · exact le_of_eq (by ring)

end Window

end

end Paper
end PierceResidues
