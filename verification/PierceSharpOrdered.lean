module

public import PierceSharpPowers

/-!
# Uniform powers 5+o(1) and 5.56+o(1) in the proof of Proposition 4.1
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {ε : ℝ}

theorem sharp_powers (he : 0 < ε) : ∀ᶠ T : ℝ in atTop,
    ∀ N : ℕ, 0 < N → log N ≤ T^50 →
      Window.endingSize N T ≤ poly T 0.51 ∧ leadingCost N T ≤ poly T 5.06 ∧
      256 * Window.endingSize N T * leadingCost N T ≤ poly T (5+ε) ∧
      512 * Window.endingSize N T * poly T 5.06 ≤ poly T (5.56+ε) := by
  have hp : 0 < ε/3 := by positivity
  filter_upwards [eventually_gt_atTop 1,Window.ending_bound hp,leading_bound hp,poly_constant hp 512,
    Window.ending_bound (by norm_num : (0:ℝ) < 0.01),
    leading_bound (by norm_num : (0:ℝ) < 0.56)] with T ht h1 h2 h3 h4 h5 N hn hl
  have hy := h1 N hn hl
  have hz := h2 N hn hl
  have hh := (Window.ending_pos hn ht.le).trans' zero_le_one
  refine ⟨(h4 N hn hl).trans ((poly_le ht).mpr (by norm_num)),
    (h5 N hn hl).trans ((poly_le ht).mpr (by norm_num)),?_,?_⟩
  · refine (mul_le_mul (mul_le_mul (show 256 ≤ poly T (ε/3) by linarith) hy hh (poly_pos ..).le)
      hz (zero_le_one.trans (leading_pos ..)) (mul_nonneg (poly_pos ..).le (poly_pos ..).le)).trans ?_
    rw [poly_mul,poly_mul]
    exact (poly_le ht).mpr (by linarith)
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul h3 hy hh (poly_pos ..).le)
      (poly_pos ..).le).trans ?_
    rw [poly_mul,poly_mul]
    exact (poly_le ht).mpr (by linarith)

/-- For every positive ε both unrounded estimates are uniform in all the
parameters of the proposition once T is large enough in terms of ε and ξ. -/
theorem ordered_powers (hξ : Tiny ξ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, 0 < N → (log N)^(1/25:ℝ) ≤ T →
    ∀ n : ℕ, ∀ hn : 0 < n, n ∣ N → ∀ ω : Weight N, ∀ W : Window ξ T, ∀ j : ℕ,
    (j:ℝ) ≤ T^20 →
      (∀ f : Bundle n (conductorCap T), (∀ r, Supports (residual r) (inputCap T) (f r)) →
        (∀ r, bounded 0 (f r)) → W.sizeAt ω f j ≤ T^(5+ε)*volume f) ∧
      (∀ U : Window ξ T, U.C = W.A → ∀ k : ℕ, (↑(k+j:ℕ):ℝ) ≤ T^20 →
        W.sizeAt ω (centered (U.preceding ω hn (conductorCap T) k)) j ≤
          T^(5.56+ε)*(3/4:ℝ)^j) := by
  filter_upwards [order_uniform hξ,sharp_powers he] with T h hp N hn ht n h0 hd ω W j hj
  have s := h N hn ht
  obtain ⟨h1,h2,h3,h4⟩ := hp N hn s.level
  have hs : 2 ≤ T := by linarith [s.large]
  have hc := W.pos.trans_le W.order
  rw [← poly_real s.time,← poly_real s.time]
  constructor
  · intro f hf hl
    exact (W.sharp_point ω s h0 hd (cap_log _) hf (cap_room hs hc W.top hj) hj hl h1).trans
      (mul_le_mul_of_nonneg_right h3 (volume_pos _))
  intro U ha k hi
  have hb := cap_room hs hc W.top hi
  have hu := (Nat.le_mul_of_pos_left _ (cap_positive T)).trans hb
  exact (U.sharp_restart W ω ha s h0 hd (cap_log _) hu hi h1 h2).trans
    (mul_le_mul_of_nonneg_right h4 (by positivity))

end

end Paper
end PierceResidues
