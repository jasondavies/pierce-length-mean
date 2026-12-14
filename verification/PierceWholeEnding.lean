module

public import PierceSharpRecurrence

/-!
# The bound of (4.15) at every output cutoff for the actual ordered sums
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {f : Div n → Space B} {o k L : ℕ}

namespace Window

variable (W : Window ξ T) (ω : Weight N)

/-- Index zero starts at stage o+3. The arbitrary choices of the maximizing
cutoff have been made separately for every output divisor. -/
theorem whole_ending (hn : 0 < n) (s : Scale ξ T) (hb : log B ≤ T^50)
    (hf : ∀ r, Supports (residual r) Q (f r)) (ht : Q*W.C^(o+L+3) ≤ B) :
    W.sizeAt ω f (o+L+3) ≤
      ∑ k ∈ range (L+1), ∑ r, W.bill ω f o (L-k) r *
        (√(∑ t ∈ (n / r.val).divisors, 1 / (t : ℝ)) *
          √(2*(1+PierceResidues.harmonic W.C) * (1/2 : ℝ)^k)) := by
  let D := fun j R c => ‖dotState (W.frame ω f (o+j+3)) R c‖
  let R := fun t => maximizing W.C (W.frame ω f (o+L+3) t)
  refine le_trans ?_ (ordered_tail hn W.C W.start (fun i _ => W.start_le i)
    (keepFactor ξ T) D (W.bill ω f o) L (fun _ _ _ => norm_nonneg _)
    (W.bill_pos ω f o) (W.bill_init ω f o) ?_ R)
  · simp only [D,R,dotState_atom]
    exact le_rfl
  intro j hj R c
  refine W.bill_step ω hn s hb hf ?_ R c
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (W.pos.trans_le W.order) (by omega))) ht

theorem cost_zero (hd : n ∣ N) (hn : 0 < N) (ht : 1 ≤ T)
    (hf : ∀ r, bounded 0 (f r)) (hi : j ≤ 3) :
    W.sizeAt ω f j ≤ (1 + profileSize T * harmonic N^3) * volume f := by
  have hv := volume_pos f
  have hp := profileSize_nonneg T
  have hh := harmonic_one_le hn
  have h0 : 0 ≤ harmonic N := by linarith
  let S := fun j => W.frame ω f j
  have h1 : Layer (0+T) (profile 0) (S 1) (harmonic N*volume f) :=
    (W.advance_layer ω whole hd hn pointOne_nonneg (W.init_point ω hf)).up pointOne_convolve
  have h2 : Layer (0+T+T) (profile 1) (S 2) (harmonic N*(harmonic N*volume f)) :=
    W.advance_profile ω whole hd hn h1
  have h3 : Layer (0+T+T+T) (profile 2) (S 3) (harmonic N*(harmonic N*(harmonic N*volume f))) :=
    W.advance_profile ω whole hd hn h2
  by_cases hz : j = 0
  · rw [hz,sizeAt_zero]
    exact le_mul_of_one_le_left hv (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hh hi) hp).trans (le_add_of_nonneg_left zero_le_one)) hv)
  rw [mul_assoc]
  interval_cases j
  · contradiction
  · rw [pow_one]
    exact h1.sharp_norm (T := T) (by linarith) (by decide) W.C
  · rw [sq,mul_assoc (harmonic N)]
    exact h2.sharp_norm (T := T) (by linarith) (by decide) W.C
  · rw [pow_succ',sq,mul_assoc (harmonic N),mul_assoc (harmonic N)]
    exact h3.sharp_norm (T := T) (by linarith) (by decide) W.C

def endingSize (N : ℕ) (T : ℝ) := √(harmonic N) * √(6*T)

theorem endingCost (hn : 0 < N) (hd : n ∣ N) (ht : 1 ≤ T) (r : Div n) :
    √(∑ t ∈ (n / r.val).divisors, 1/(t:ℝ)) *
      √(2*(1+PierceResidues.harmonic W.C)) ≤ endingSize N T := by
  have h1 : (∑ t ∈ (n/r.val).divisors, 1/(t:ℝ)) ≤ harmonic N :=
    harmonic_mono hn ((residual_dvd r).trans hd)
  have h2 : PierceResidues.harmonic W.C ≤ 1 + T := by
    rw [PierceResidues.harmonic, Fin.sum_univ_eq_sum_range (fun a : ℕ => 1/(a:ℝ))]
    refine le_trans ?_ ((harmonic_initial (W.pos.trans_le W.order)).trans (by linarith [W.top]))
    rw [← sum_filter_of_ne (p := fun a => 0 < a) (by
      intro a _ hp
      by_contra h
      simp [Nat.eq_zero_of_not_pos h] at hp)]
    exact sum_le_sum_of_subset_of_nonneg (fun _ ha => mem_Icc.mpr
      ⟨(mem_filter.mp ha).2, (mem_range.mp (mem_filter.mp ha).1).le⟩) (fun _ _ _ => by positivity)
  exact mul_le_mul (sqrt_le_sqrt h1) (sqrt_le_sqrt (by linarith)) (by positivity) (by positivity)

end Window

end

end Paper
end PierceResidues
