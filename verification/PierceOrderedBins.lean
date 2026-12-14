module

public import PierceBinOperators

/-!
# Small gcd and projection estimates for general ordered averages
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

theorem Blend.slices {s : Finset ι} {z : ι → ℂ} (h : Blend s z)
    (ξ T β : ℝ) (r : ℕ → ℕ) (f : ι → Space B) :
    ∑ d ∈ Icc 1 B, sliceCost ξ T β r (row (∑ i ∈ s, z i • f i) d) ≤
      ∑ i ∈ s, ‖z i‖ * ∑ d ∈ Icc 1 B, sliceCost ξ T β r (row (f i) d) := by
  have h0 : ∀ d, row (∑ i ∈ s, z i • f i) d = ∑ i ∈ s, z i • row (f i) d := by
    intro d
    funext
    simp only [row_sum,row_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [h0,sliceCost,sliceRow_sum,sliceRow_smul,mul_sum]
  rw [sum_comm (s := s)]
  refine sum_le_sum fun _ _ => ?_
  rw [sum_comm (s := s)]
  exact sum_le_sum fun _ _ => h.row_bound _

namespace Window

variable (W : Window ξ T) (c b : Blocks) (p : Mode) (F : ℕ → Space B)

theorem average_projection (s : Scale ξ T) (hb : log B ≤ T^50)
    {β : ℝ} (hl : 0.02 ≤ β) (ht : β ≤ 0.70) (q : ℚ) (R : ℕ) :
    rationalEnergy ξ T β q (W.average c p F R) ≤ growth T (-β/3)*(peak W.C F)^2 := by
  refine (rational_energy_le ..).trans (((W.blend R).slices _ _ _ _
    (fun J => J.packet.op B (J.weighted (c.select p)) (F J.Y))).trans ?_)
  refine (W.blend R).sum_bound (mul_nonneg (growth_pos ..).le (sq_nonneg _)) fun J hj => ?_
  exact (J.packet.projection s hb hl ht (c.fits p J) _ _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (peak_bound _ (W.below hj)) 2)
      (growth_pos ..).le)

theorem leading_bin {J : Slot ξ T} (hj : J ∈ W.bins) (s : Scale ξ T) :
    J.packet.leading (J.weighted (c.select W.plus)) := by
  refine J.packet.signs_plus s ?_
  intro a ha d _ he
  have hw := c.selected W.plus a d (right_ne_zero_of_mul he)
  rw [plus,W.start_eq hj (mem_filter.mp ha).1] at hw
  exact hw

theorem following_bin {J : Slot ξ T} (hj : J ∈ W.bins) :
    J.packet.following (J.weighted (c.select W.afterHigh)) := by
  apply J.packet.signs_minus
  intro a ha d _ he
  have hw := c.selected W.afterHigh a d (right_ne_zero_of_mul he)
  rw [afterHigh,minus,plus,W.start_eq hj (mem_filter.mp ha).1] at hw
  exact hw

theorem average_prior (s : Scale ξ T) (hb : log B ≤ T^50) (R : ℕ) :
    Prior ξ T (W.average c W.plus F R) (peak W.C F) := by
  refine (W.blend R).prior fun J hj => J.packet.prior s hb
    (c.fits W.plus J) (W.leading_bin c (mem_filter.mp hj).1 s) (peak_bound _ (W.below hj))

/-- The ordered version of Lemma 3.1. The first sign may be restricted
independently of the second bin. -/
theorem average_high (s : MomentScale ξ T) (hb : log B ≤ T^50) (R : ℕ) :
    ‖W.average b W.afterHigh (W.average c p F) R‖ ≤
      growth T (-0.000000025) * peak W.C F := by
  have hn := mul_nonneg (growth_pos T (-0.000000025)).le (peak_pos W.C F)
  refine (W.blend _).vector hn fun J hj => ?_
  simp only [average,map_sum,map_smul]
  refine (W.blend _).vector hn fun K hk => ?_
  exact (K.packet.minus_high J.packet s hb (c.fits p K)
    (b.fits W.afterHigh J) (W.following_bin b (mem_filter.mp hj).1) _).trans
    (mul_le_mul_of_nonneg_left (peak_bound _ (W.below hk)) (growth_pos ..).le)

end Window

/-- Lemma 3.1, uniformly over both bin operators. -/
theorem small_gcd_cancellation (hξ : Tiny ξ) :
    ∀ᶠ T : ℝ in atTop, ∀ B : ℕ, log B ≤ T^50 → ∀ P Q : Packet ξ T,
    ∀ c b, P.fits c → Q.fits b →
    (∀ a ∈ Q.digits, ∀ d > 0, b a d ≠ 0 → ¬largeSign T Q.Y a d ∧ high T (source a d)) →
    ∀ f : Space B, ‖Q.op B b (P.op B c f)‖ ≤ exp (-0.000000025*T)*‖f‖ := by
  filter_upwards [moments_eventually hξ] with T h B hb P Q c b hc hh he f
  exact P.minus_high Q h hb hc hh (Q.signs_minus he) f

end

end Paper
end PierceResidues
