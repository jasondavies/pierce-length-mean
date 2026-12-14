module

public import PierceWholeEnding

/-!
# A quantitative version of the geometric iteration after (4.15)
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

theorem Start.entry (h : Start ξ T σ o f Z) (ho : o+2 ≤ j) : entrySize j f ≤ Z := by
  obtain ⟨u,hu,hs,hc⟩ := h.coordinates
  rw [entrySize,seedSize]
  split
  · next h' => exact h.early (by omega)
  · exact (sum_le_sum (fun r _ => coordinateMax_le (hc r) (hu r))).trans hs

theorem Start.absorb (h : Start ξ T σ o f Z) (s : OrderScale N ξ T) :
    (2+harmonic N)*growth T (-0.002*ξ) * volume f ≤ Z := by
  have hv := volume_pos f
  have hx := s.absorb_low (by norm_num : (3:ℝ)/4 ≤ 1)
  rw [one_pow,mul_one] at hx
  exact (mul_le_mul_of_nonneg_right hx hv).trans h.norm

def leadingCost (N : ℕ) (T : ℝ) := 1 + lowCost N T

theorem leading_pos (N : ℕ) (T : ℝ) : 1 ≤ leadingCost N T :=
  le_add_of_nonneg_right (lowCost_pos ..)

theorem leading_bound (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, 0 < N → log N ≤ T^50 → leadingCost N T ≤ poly T (4.5+ε) := by
  filter_upwards [eventually_ge_atTop 1,lowCost_bound (half_pos he),
    poly_constant (half_pos he) 2] with T ht h1 h2 N hn hl
  have hh := h1 N hn hl
  have hp := poly_one ht (show 0 ≤ 4.5+ε/2 by linarith)
  refine le_trans (by unfold leadingCost; linarith : leadingCost N T ≤ 2*poly T (4.5+ε/2)) ?_
  refine (mul_le_mul_of_nonneg_right h2 (poly_pos ..).le).trans ?_
  rw [poly_mul]
  exact le_of_eq (by congr 1; ring)

theorem leading_initial (N : ℕ) (T : ℝ) :
    1 + profileSize T * harmonic N^3 ≤ leadingCost N T := by
  have hh : 0 ≤ harmonic N := by unfold harmonic; positivity
  have h1 : 0 ≤ profileSize T * harmonic N^2 * (6+2*harmonic N) := by
    have := profileSize_nonneg T
    positivity
  unfold leadingCost lowCost leaveCost
  linear_combination h1

namespace Window

theorem ending_bound (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, 0 < N → log N ≤ T^50 → endingSize N T ≤ poly T (0.5+ε) := by
  filter_upwards [eventually_gt_atTop 0,harmonic_uniform he,poly_constant he 6]
    with T ht h1 h2 N hn hl
  have h3 : T = poly T 1 := by simpa using (poly_nat ht 1).symm
  have hh := harmonic_one_le hn
  refine le_of_sq_le_sq ?_ (poly_pos ..).le
  rw [endingSize,mul_pow,sq_sqrt (by linarith),sq_sqrt (by positivity)]
  refine (mul_le_mul (h1 N hn hl) (mul_le_mul_of_nonneg_right h2 ht.le) (by positivity)
    (poly_pos ..).le).trans ?_
  nth_rw 3 [h3]
  rw [poly_mul,poly_mul,sq,poly_mul]
  exact le_of_eq (by congr 1; ring)

theorem ending_pos (hn : 0 < N) (ht : 1 ≤ T) : 1 ≤ endingSize N T :=
  one_le_mul_of_one_le_of_one_le (one_le_sqrt.mpr (harmonic_one_le hn))
    (one_le_sqrt.mpr (by linarith))

variable (W : Window ξ T) (ω : Weight N)

theorem sharp_price (s : OrderScale N ξ T) (hd : n ∣ N) (h : Start ξ T σ o f Z)
    (hb : log B ≤ T^50) (hj : (↑(o+j+3:ℕ):ℝ) ≤ T^20) (hm : leadingCost N T*Z ≤ M) :
    ∑ r, W.fee ω (W.frame ω f (o+j+2)) r ≤
      growth T (-0.00000001)*(W.sizeAt ω f (o+j+2)+W.sizeAt ω f (o+j+1)) +
      M * σ^(j+1) := by
  have hp := h.nonneg
  have hz := h.pos
  have hi : o+2 ≤ o+j+1+1 := by omega
  refine (W.gap_sharp ω s hd h.rate h.mass h.max hb (le_trans (by omega) hi) hj).trans
    (add_le_add_right ?_ _)
  have h1 := h.absorb s
  have h2 := mul_le_mul_of_nonneg_left (h.entry hi) (lowCost_pos N T)
  have h3 : (2+harmonic N) * (leaveCost N T * entrySize (o+j+1+1) f +
      growth T (-0.002*ξ) * volume f) ≤ leadingCost N T * Z := by
    unfold leadingCost lowCost at *
    linear_combination h1 + h2
  rw [leaveBound,mul_left_comm]
  rw [mul_comm M]
  exact mul_le_mul (pow_le_pow_of_le_one hp h.max (by omega)) (h3.trans hm)
    (by have := harmonic_one_le s.number; have := leaveCost_pos N T; have := volume_pos f
        have := entrySize_pos (o+j+1+1) f; have := growth_pos T (-0.002*ξ); positivity) (by positivity)

theorem sharp_iteration (s : OrderScale N ξ T) (hn : 0 < n) (hd : n ∣ N)
    (h : Start ξ T σ o f Z) (hb : log B ≤ T^50)
    (hf : ∀ r, Supports (residual r) Q (f r)) (ht : Q*W.C^(o+L+3) ≤ B)
    (hj : (↑(o+L+3:ℕ):ℝ) ≤ T^20) (hm : leadingCost N T*Z ≤ M)
    (hi : ∀ i ≤ o+3, W.sizeAt ω f i ≤ M) (he : endingSize N T ≤ poly T 0.51) :
    W.sizeAt ω f (o+L+3) ≤ 128 * endingSize N T * M * σ^(L+3) := by
  let D := fun j R c => ‖dotState (W.frame ω f (o+j+3)) R c‖
  let R := fun j t => maximizing W.C (W.frame ω f (o+j+3) t)
  have hn' := s.number
  have ht' := s.largeT.le
  have ha := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 256)) (growth_pos ..).le).trans s.absorb_error
  rw [Nat.add_assoc o L 3]
  refine Fourier.ordered_decay hn W.start (fun i _ => W.start_le i) (keepFactor ξ T)
    D (W.bill ω f o) L (fun _ _ _ => norm_nonneg _) (W.bill_pos ω f o) (W.bill_init ω f o)
    ?_ R (fun i => W.sizeAt ω f (o+i)) ?_ _ σ _ M (W.endingCost hn' hd ht')
    (ending_pos hn' ht') h.rate (growth_pos ..).le
    ((mul_nonneg (zero_le_one.trans (leading_pos ..)) h.pos).trans hm) ha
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
    exact W.sharp_price ω s hd h hb ((Nat.cast_le.mpr (by omega)).trans hj) hm

end Window

end

end Paper
end PierceResidues
