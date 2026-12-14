module

public import PierceIterate

/-!
# General initial states and a common iteration bound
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

namespace Window

variable (W : Window ξ T) (ω : Weight N)

theorem initial_cost (s : Scale ξ T) (hb : log B ≤ T^50) (f : Div n → Space B)
    (j : ℕ) :
    W.sizeAt ω f j ≤ growth T ((j:ℝ)*(31*ξ)) * volume f := by
  induction j with
  | zero =>
    rw [Nat.cast_zero,zero_mul,growth_zero,one_mul]
    exact W.output_base ω f
  | succ j ih =>
    refine (W.advance_basic ω whole s hb (W.frame ω f j)).trans
      ((mul_le_mul_of_nonneg_left ih (growth_pos ..).le).trans ?_)
    rw [← mul_assoc,growth_mul,Nat.cast_succ,add_mul,one_mul,add_comm]

theorem order_cost (s : OrderScale N ξ T) (hn : 0 < n) (hd : n ∣ N)
    (h : Start ξ T σ o f Z) (ho : o ≤ 1) (hb : log B ≤ T^50)
    (hf : ∀ r, Supports (residual r) Q (f r)) (ht : Q*W.C^j ≤ B)
    (hj : (j:ℝ) ≤ T^20) (hm : poly T 4.54*Z ≤ M)
    (hi : ∀ i ≤ o+3, W.sizeAt ω f i ≤ M) :
    W.sizeAt ω f j ≤ poly T 0.515 * M * σ^j := by
  have hp := h.nonneg
  have hm' := (mul_nonneg (poly_pos ..).le h.pos).trans hm
  have cst : 256 ≤ poly T 0.515 :=
    (s.cst (by norm_num)).trans ((poly_le s.largeT).mpr (by norm_num))
  by_cases hv : j ≤ o+3
  · refine (hi j hv).trans ?_
    have he : (1:ℝ) ≤ poly T 0.515 * σ^j := by
      refine le_trans (b := 256*(3/4:ℝ)^4) (by norm_num) ?_
      exact mul_le_mul cst ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by omega : j ≤ 4)).trans (pow_le_pow_left₀ (by norm_num) h.rate _)) (by norm_num)
        (poly_pos ..).le
    rw [mul_right_comm]
    exact le_mul_of_one_le_left hm' he
  obtain ⟨L,e⟩ : ∃ L, j = o+L+3 := ⟨j-(o+3),by omega⟩
  subst j
  refine (W.upper_order ω s hn hd h hb hf ht hj hm hi).trans ?_
  have h0 : 128*poly T 0.51 ≤ poly T 0.515*σ^o := by
    have h1 : 256*poly T 0.51 ≤ poly T 0.515 := by
      refine (mul_le_mul_of_nonneg_right (s.cst (by norm_num)) (poly_pos ..).le).trans ?_
      rw [poly_mul]
      exact (poly_le s.largeT).mpr (by norm_num)
    have h2 := (pow_le_pow_of_le_one hp h.max ho)
    rw [pow_one] at h2
    linarith only [h1,mul_le_mul_of_nonneg_left (h.rate.trans h2) (poly_pos T 0.515).le,
      poly_pos T 0.515]
  rw [Nat.add_assoc,pow_add σ o,← mul_assoc,mul_right_comm (poly ..)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h0 hm') (by positivity)

theorem general_run (s : OrderScale N ξ T) (hn : 0 < n) (hd : n ∣ N)
    (hs : 3/4 ≤ σ) (hm : σ ≤ 1) (h : ∀ r, speed σ (f r)) (hb : log B ≤ T^50)
    (hf : ∀ r, Supports (residual r) Q (f r)) (ht : Q*W.C^j ≤ B) (hj : (j:ℝ) ≤ T^20) :
    W.sizeAt ω f j ≤ growth T (100*ξ) * volume f * σ^j := by
  have hp : 0 ≤ σ := by linarith
  have h0 := volume_pos f
  refine (W.order_cost ω s hn hd (Start.simple s.toScale hs hm h) (by decide) hb hf ht hj
    (M := growth T (99*ξ) * volume f) ?_ ?_).trans ?_
  · refine mul_le_mul_of_nonneg_right ((s.grow (by norm_num)).trans
      ((growth_le s.time).mpr ?_)) h0
    linarith [s.sizes.1,s.sizes.2,s.pos]
  · intro i hi
    have h3 : (i:ℝ) ≤ 3 := by exact_mod_cast (show i ≤ 3 by omega)
    refine (W.initial_cost ω s.toScale hb f i).trans (mul_le_mul_of_nonneg_right
      ((growth_le s.time).mpr ?_) h0)
    nlinarith [s.pos]
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ h0) (by positivity)
    refine (mul_le_mul_of_nonneg_right (s.grow (by norm_num)) (growth_pos ..).le).trans ?_
    rw [growth_mul]
    exact (growth_le s.time).mpr (by linarith [s.sizes.1,s.sizes.2])

end Window


end

end Paper
end PierceResidues
