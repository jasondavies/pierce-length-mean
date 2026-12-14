module

public import PierceUniformScale

/-!
# Proposition 4.1 with the stated cutoff and all three bounds
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

namespace Window

variable (U W : Window ξ T)

/-- At adjacent intervals the two sets of bin scalars can be arbitrary. -/
theorem tint_both (h : U.C = W.A) :
    ∃ q : ℕ → ℂ, (∀ a, ‖q a‖ ≤ 1) ∧ U.tint q ∧ W.tint q := by
  let q := fun a => if a < U.C then U.z (U.start a) else W.z (W.start a)
  refine ⟨q,?_,?_,?_⟩
  · intro a
    unfold q
    split
    · exact U.size _
    · exact W.size _
  · exact fun a ha => ite_eq_left (U.mem_use ha).2.1
  · exact fun a ha => ite_eq_right (not_lt.mpr
      (h.le.trans ((W.use_sub ha).1.trans (W.start_le a))))

/-- The actual output of the preceding run at its last cutoff,
starting with the uniform density at the divisor one. -/
def preceding (ω : Weight N) (hn : 0 < n) (B k : ℕ) :=
  sliceAt (U.frame ω (initialState hn B) k) U.C

theorem after_preceding {k : ℕ} (s : OrderScale N ξ T) (h : U.C = W.A) (ω : Weight N)
    (hn : 0 < n) (hd : n ∣ N) (hi : ((↑(k+j:ℕ)):ℝ) ≤ T^20) :
    W.sizeAt ω (centered (U.preceding ω hn (conductorCap T) k)) j ≤ T^(5.59:ℝ)*(3/4:ℝ)^j := by
  obtain ⟨q,hq,hu,hw⟩ := U.tint_both W h
  have hb := cap_room (by linarith [s.large] : 2 ≤ T) (W.pos.trans_le W.order) W.top hi
  rw [preceding,U.frame_end ω hu,← poly_real s.time]
  exact U.centered_run W h ω s hn hd (cap_log T) ((Nat.le_mul_of_pos_left _ (cap_positive T)).trans
    hb) hi hq hu hw

end Window

/-- Proposition 4.1. The bound is uniform in the denominator, window,
weight and input, including independently chosen bin scalars in the
preceding run. Each output divisor has its own maximum over cutoffs. -/
theorem ordered_estimates (hξ : Tiny ξ) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, 0 < N → (log N)^(1/25:ℝ) ≤ T →
    ∀ n : ℕ, ∀ hn : 0 < n, n ∣ N → ∀ ω : Weight N, ∀ W : Window ξ T, ∀ j : ℕ,
    (j:ℝ) ≤ T^20 →
      (∀ f : Bundle n (conductorCap T), (∀ r, Supports (residual r) (inputCap T) (f r)) →
        W.sizeAt ω f j ≤ exp (100*ξ*T)*volume f ∧
        ((∀ r, noMass (f r)) → W.sizeAt ω f j ≤ exp (100*ξ*T)*volume f*(3/4:ℝ)^j) ∧
        ((∀ r, bounded 0 (f r)) → W.sizeAt ω f j ≤ T^(5.06:ℝ)*volume f)) ∧
      (∀ U : Window ξ T, U.C = W.A → ∀ k : ℕ, (↑(k+j:ℕ):ℝ) ≤ T^20 →
        W.sizeAt ω (centered (U.preceding ω hn (conductorCap T) k)) j ≤
          T^(5.59:ℝ)*(3/4:ℝ)^j) := by
  filter_upwards [order_uniform hξ] with T h N hp ht n hn hd ω W j hj
  have s := h N hp ht
  have hb := cap_room (by linarith [s.large] : 2 ≤ T) (W.pos.trans_le W.order) W.top hj
  refine ⟨fun f hf => ⟨?_,?_,?_⟩,fun U he k hk => U.after_preceding W s he ω hn hd hk⟩
  · simpa only [one_pow,mul_one,growth] using W.general_run ω s hn hd
      (by norm_num : (3:ℝ)/4 ≤ 1) le_rfl (fun _ => .inl rfl) (cap_log T) hf hb hj
  · intro hm
    exact W.general_run ω s hn hd le_rfl (by norm_num) (fun r => .inr (hm r)) (cap_log T) hf hb hj
  intro hl
  rw [← poly_real s.time]
  exact W.point_run ω s hn hd (cap_log T) hf hb hj hl

end

end Paper
end PierceResidues
