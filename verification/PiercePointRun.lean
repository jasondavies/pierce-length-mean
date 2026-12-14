module

public import PierceRunCost

/-!
# The polynomial estimate for inputs at conductor one
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B j X : ℕ} {ξ T σ M b : ℝ}

variable {Z : ℝ} {o k : ℕ} {f : Div n → Space B}

variable {Q : ℕ}

theorem OrderScale.three_cost (s : OrderScale N ξ T) {i : ℕ} (hi : i ≤ 3) :
    poly T 4.51 * harmonic N^i ≤ poly T 4.54 := by
  refine (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ (harmonic_one_le s.number) hi).trans
    (pow_le_pow_left₀ (zero_le_one.trans (harmonic_one_le s.number)) s.small_cost 3))
    (poly_pos ..).le).trans ?_
  rw [pow_succ,sq,poly_mul,poly_mul,poly_mul]
  exact (poly_le s.largeT).mpr (by norm_num)

namespace Window

variable (W : Window ξ T) (ω : Weight N)

theorem point_three (s : OrderScale N ξ T) (hd : n ∣ N) (hf : ∀ r, bounded 0 (f r))
    (i : ℕ) (hi : i ≤ 3) :
    W.sizeAt ω f i ≤ poly T 4.54 * volume f := by
  have hv := volume_pos f
  have ht := s.time
  let S := fun j => W.frame ω f j
  have h1 : Layer (0+T) (profile 0) (S 1) (harmonic N*volume f) :=
    (W.advance_layer ω whole hd s.number pointOne_nonneg (W.init_point ω hf)).up pointOne_convolve
  have h2 : Layer (0+T+T) (profile 1) (S 2) (harmonic N*(harmonic N*volume f)) :=
    W.advance_profile ω whole hd s.number h1
  have h3 : Layer (0+T+T+T) (profile 2) (S 3) (harmonic N*(harmonic N*(harmonic N*volume f))) :=
    W.advance_profile ω whole hd s.number h2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (s.three_cost hi) hv)
  rw [mul_assoc]
  interval_cases i
  · rw [pow_zero,one_mul]
    exact (W.output_base ω _).trans
      (le_mul_of_one_le_left hv (poly_one s.largeT.le (by norm_num)))
  · rw [pow_one]
    exact h1.norm s.ready (by linarith) (by decide) W.C
  · rw [sq,mul_assoc (harmonic N)]
    exact h2.norm s.ready (by linarith) (by decide) W.C
  · rw [pow_succ',sq,mul_assoc (harmonic N),mul_assoc (harmonic N)]
    exact h3.norm s.ready (by linarith) (by decide) W.C

theorem point_run (s : OrderScale N ξ T) (hn : 0 < n) (hd : n ∣ N)
    (hb : log B ≤ T^50) (hf : ∀ r, Supports (residual r) Q (f r))
    (ht : Q*W.C^j ≤ B) (hj : (j:ℝ) ≤ T^20) (hl : ∀ r, bounded 0 (f r)) :
    W.sizeAt ω f j ≤ poly T 5.06 * volume f := by
  have h := Start.simple s.toScale (by norm_num : (3:ℝ)/4 ≤ 1) le_rfl
    (fun r => (Or.inl rfl : speed 1 (f r)))
  refine (W.order_cost ω s hn hd h (by decide) hb hf ht hj le_rfl
    (W.point_three ω s hd hl)).trans ?_
  rw [one_pow,mul_one,← mul_assoc,poly_mul]
  exact mul_le_mul_of_nonneg_right ((poly_le s.largeT).mpr (by norm_num)) (volume_pos _)

theorem restart_run (s : OrderScale N ξ T) (hn : 0 < n) (hd : n ∣ N)
    (hb : log B ≤ T^50) (hf : ∀ r, Supports (residual r) Q (f r))
    (ht : Q*W.C^j ≤ B) (hj : (j:ℝ) ≤ T^20)
    (h : Start ξ T (3/4) 1 f 1)
    (hi : ∀ i ≤ 4, W.sizeAt ω f i ≤ 2*poly T 5.06) :
    W.sizeAt ω f j ≤ poly T 5.59 * (3/4:ℝ)^j := by
  refine (W.order_cost ω s hn hd h le_rfl hb hf ht hj (M := poly T 5.07)
    (by rw [mul_one]; exact (poly_le s.largeT).mpr (by norm_num)) ?_).trans ?_
  · intro i h'
    refine (hi i h').trans ((mul_le_mul_of_nonneg_right (s.cst (by norm_num))
      (poly_pos ..).le).trans ?_)
    rw [poly_mul]
    exact (poly_le s.largeT).mpr (by norm_num)
  · rw [poly_mul]
    exact mul_le_mul_of_nonneg_right ((poly_le s.largeT).mpr (by norm_num)) (by positivity)

end Window


end

end Paper
end PierceResidues
