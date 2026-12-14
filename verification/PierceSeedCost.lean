module

public import PierceTauMean

/-!
# Initial norm of the weighted sum below the bottom cutoff
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


variable {k : ℕ} {F : Toll} {E : ℝ} {q : ℕ → ℂ}

def under (F : Toll) (E : ℝ) : Gate := fun m u => F m u ≤ E

theorem seed_limit (hu : u ∈ words 1 R) (h : atCount (under (seedCost R) E) k n u) :
    ∏ a ∈ u, tau a ≤ exp E / baseFee R ^ k := by
  obtain ⟨hk,hl⟩ := h
  unfold under seedCost at hl
  rw [hk] at hl
  have hp : 0 < baseFee R ^ k := pow_pos (by linarith [baseFee_large R]) _
  exact (le_div_iff₀ hp).mpr ((log_le_iff_le_exp
    (mul_pos (lt_of_lt_of_le zero_lt_one (bottom_weight hu)) hp)).mp hl)

theorem seed_price (hn : 0 < n) (hR : 0 < R)
    (hq : ∀ a, ‖q a‖ ≤ 1) (ω : Weight N) (ht : R^k ≤ B) (E : ℝ) :
    volume (batch n B q ω 1 R (atCount (under (seedCost R) E) k) (initialState hn B)) ≤ exp E := by
  let P := atCount (under (seedCost R) E) k
  let K := acceptedSet 1 R n P
  let V := exp E / baseFee R ^ k
  by_cases he : K = ∅
  · simp only [volume,batch_component]
    change ∑ r : Div n, ‖synthesis B (K.filter _) _ _‖ ≤ _
    simp [he,synthesis,(exp_pos E).le]
  obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨hw,hP⟩ := mem_filter.mp hu
  have hv : 1 ≤ V := (bottom_weight hw).trans (seed_limit hw hP)
  have hs : K ⊆ words 1 R := filter_subset ..
  have hd (v : Finset ℕ) (h : v ∈ K) : v.card = k := (mem_filter.mp h).2.1
  have hl (v : Finset ℕ) (h : v ∈ K) : product v ≤ B := by
    have g := product_le (mem_words.mp (hs h))
    rw [hd _ h] at g
    exact g.trans ht
  have h1 := initial_norm hn hR (le_trans zero_le_one hv) hs hd
    (fun _ h => seed_limit (hs h) (mem_filter.mp h).2)
    (fun _ h => colour_abs hq ω Nat.zero_lt_one (hs h)) hl
  have hh : √V ≤ V := sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  have hp : 0 < baseFee R ^ k := pow_pos (by linarith [baseFee_large R]) _
  refine le_trans (le_of_eq ?_) (h1.trans (le_trans (mul_le_mul_of_nonneg_right hh hp.le)
    (le_of_eq (div_mul_cancel₀ _ hp.ne'))))
  rw [volume,startCost,← sum_coe_sort n.divisors]
  exact sum_congr rfl fun r _ => congrArg norm (batch_component hn _ _ _ _ _ _ _)


end

end Paper
end PierceResidues
