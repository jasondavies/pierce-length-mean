module

public import PierceSharpCost

/-!
# The one-step recurrence and its summed error in (4.12)–(4.13)
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {f : Div n → Space B} {ε : ℝ}

namespace Window

variable (W : Window ξ T) (ω : Weight N)

theorem sizeAt_zero (f : Div n → Space B) : W.sizeAt ω f 0 = volume f := by
  apply le_antisymm (W.output_base ω _)
  refine sum_le_sum fun r _ => le_trans ?_ (peak_bound (W.frame ω f 0 r) W.order)
  have h : W.init W.A = 1 := by
    have := W.pos
    rw [init,ite_eq_left ⟨le_rfl,W.order⟩,div_self (by exact_mod_cast W.pos.ne')]
  simp only [frame,h,one_smul,le_refl]

theorem gap_sharp (s : OrderScale N ξ T) (hd : n ∣ N)
    (hs : 3/4 ≤ σ) (hm : ∀ r, speed σ (f r)) (hu : σ ≤ 1)
    (hb : log B ≤ T^50) (hi : 2 ≤ j+1) (hj : (↑(j+2:ℕ):ℝ) ≤ T^20) :
    ∑ r, W.fee ω (W.frame ω f (j+1)) r ≤
      growth T (-0.00000001)*(W.sizeAt ω f (j+1)+W.sizeAt ω f j) +
      (2+harmonic N)*leaveBound N ξ T σ (j+1) f := by
  have he := W.remove_sharp ω s hd hs hm hb hi ((Nat.cast_le.mpr (Nat.le_succ _)).trans hj)
  have he' := W.remove_sharp ω s hd hs hm hb (hi.trans (Nat.le_succ _)) hj
  have h0 := (edge_cost (ξ := ξ) (T := T) (fun r =>
    peak_pos W.C (W.advance ω W.minus (W.frame ω f (j+1)) r)) hd s.number).trans
    (mul_le_mul_of_nonneg_left he.1 (zero_le_one.trans (harmonic_one_le s.number)))
  have h1 := mul_le_mul_of_nonneg_right s.rate_one
    (show 0 ≤ W.sizeAt ω f (j+1) from budget_pos ..)
  have h2 := mul_le_mul_of_nonneg_right s.rate_two
    (show 0 ≤ W.sizeAt ω f j from budget_pos ..)
  have h3 := leaveBound_mono (f := f) hs hu hi N ξ T
  rw [fee_eq,gap_eq]
  refine (add_le_add (add_le_add ((budget_add ..).trans (add_le_add he'.1 he.2)) h0)
    (W.penalty_total _ s.toScale)).trans ?_
  unfold sizeAt at h1 h2 ⊢
  linear_combination h1 + h2 + h3

theorem fee_sharp (s : OrderScale N ξ T) (hd : n ∣ N)
    (hs : 3/4 ≤ σ) (hm : ∀ r, speed σ (f r)) (hu : σ ≤ 1)
    (hb : log B ≤ T^50) (hi : 2 ≤ j+1) (hj : (↑(j+2:ℕ):ℝ) ≤ T^20) :
    ∑ r, W.fee ω (W.frame ω f (j+1)) r ≤
      growth T (-0.001*ξ) * (W.sizeAt ω f (j+1) + W.sizeAt ω f j + σ^(j+3)*W.sizeAt ω f 0) +
      lowCost N T * σ^j * entrySize (j+1) f := by
  refine (W.gap_sharp ω s hd hs hm hu hb hi hj).trans ?_
  have h : growth T (-0.00000001) ≤ growth T (-0.001*ξ) :=
    (growth_le s.time).mpr (by linarith [s.small])
  rw [W.sizeAt_zero, mul_add _ (_+_) (σ^(j+3) * volume f),add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right h (add_nonneg (budget_pos ..) (budget_pos ..)))
    (leaveBound_cost s hs hu)

/-- Recurrence (4.12) with a single nonnegative family of errors for all
cutoffs and real divisor coefficients, and (4.13) with arbitrary ε in the
exponent 9/2+ε. The stage j+3 is at least four. -/
theorem one_step (s : OrderScale N ξ T) (hn : 0 < n) (hd : n ∣ N)
    (hs : 3/4 ≤ σ) (hm : ∀ r, speed σ (f r)) (hu : σ ≤ 1)
    (hb : log B ≤ T^50) (hf : ∀ r, Supports (residual r) Q (f r))
    (ht : Q*W.C^(j+3) ≤ B) (hi : 1 ≤ j) (hj : (↑(j+3:ℕ):ℝ) ≤ T^20)
    (he : lowCost N T ≤ poly T (4.5+ε)) :
    ∃ v : Div n → ℝ, (∀ r, 0 ≤ v r) ∧
      (∀ R : ℕ, ∀ c : Div n → ℝ,
        ‖dotState (W.frame ω f (j+3)) R c‖ ≤
        (∑ r, v r * |c r|) + Fourier.diagNorm (C := W.C) W.start R
          (weightedState (W.frame ω f (j+2)) ξ T W.start c)) ∧
      ∑ r, v r ≤ growth T (-0.001*ξ) *
        (W.sizeAt ω f (j+1) + W.sizeAt ω f j + σ^(j+3)*W.sizeAt ω f 0) +
        poly T (4.5+ε) * σ^j * entrySize (j+1) f := by
  refine ⟨W.fee ω (W.frame ω f (j+1)), W.fee_nonneg ω _,?_,?_⟩
  · intro R c
    refine W.recurrence ω (W.frame ω f (j+1)) hn s.toScale hb
      (W.advance_support ω W.plus (W.frame_support ω hf _)) ?_ R c
    simpa only [pow_succ,← mul_assoc] using ht
  have hp : 0 ≤ σ := by linarith
  refine (W.fee_sharp ω s hd hs hm hu hb (by omega)
    ((Nat.cast_le.mpr (Nat.le_succ _)).trans hj)).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (by positivity)) (entrySize_pos ..)) _

end Window

end

end Paper
end PierceResidues
