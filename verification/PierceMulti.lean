module

public import PierceBadDigits
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The exponentially tilted weight of an exceptional bin
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {p q z : ℝ}

namespace Slot

variable (J : Slot ξ T)

theorem multi_point (hz : 0 ≤ z) (ht : z*p ≤ 1) (hq : 0 < p) (hj : 2 ≤ j) :
    z^j ≤ (z*p)^2 * (1/p)^j := by
  refine le_trans (b := (z*p)^j * (1/p)^j) (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) ht hj) (by positivity))
  rw [← mul_pow]
  field_simp

theorem multi_price (hz : 0 ≤ z) (ht : z*binMass J.Y J.R ≤ 1) :
    ∑ u ∈ words J.Y J.R with 2 ≤ u.card, mass J.Y J.R u * z^u.card ≤
      3 * (z*binMass J.Y J.R)^2 := by
  let x := 1 / binMass J.Y J.R
  have hp := J.mass_pos
  have hx : 0 ≤ x := by unfold x; positivity
  have hh : mu J.Y J.R ≤ binMass J.Y J.R :=
    sum_le_sum fun a ha => one_div_le_one_div_of_le
      (Nat.cast_pos.mpr (J.positive ha)) (le_add_of_nonneg_right zero_le_one)
  have h0 : (x-1)*mu J.Y J.R ≤ 1 := by
    have hx' : x*binMass J.Y J.R = 1 := one_div_mul_cancel hp.ne'
    have hm : 0 ≤ mu J.Y J.R := sum_nonneg fun _ _ => by positivity
    linarith [mul_le_mul_of_nonneg_left hh hx]
  have he : exp ((x-1)*mu J.Y J.R) ≤ 3 :=
    (exp_le_exp.mpr h0).trans (by linarith [exp_one_lt_d9])
  rw [mul_comm (3:ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((moment J.pos J.order.le hx).trans he) (sq_nonneg _))
  rw [mul_sum]
  refine (sum_le_sum (g := fun u => (z*binMass J.Y J.R)^2 * (mass J.Y J.R u * x^u.card))
    ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun u _ _ => mul_nonneg (sq_nonneg _) (mul_nonneg (mass_nonneg ..) (by positivity))))
  intro u hu
  rw [mul_left_comm ((z*_)^2)]
  exact mul_le_mul_of_nonneg_left (multi_point hz ht hp (mem_filter.mp hu).2) (mass_nonneg ..)

theorem single_price (hz : 0 ≤ z) :
    ∑ u ∈ words J.Y J.R with u.card = 1 ∧ rare N J u, mass J.Y J.R u * z^u.card ≤
      z * priceBad N J := by
  let S := (words J.Y J.R).filter fun u => u.card = 1 ∧ rare N J u
  have he : ∀ u ∈ S, ∃ a ∈ J.all, badDigit N ξ T a ∧ u = {a} := by
    intro u hu
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hu
    obtain ⟨a,ha,hb,hc⟩ := h2.resolve_left (by omega)
    exact ⟨a,ha,hc,eq_singleton_iff_unique_mem.mpr
      ⟨hb,fun _ hd => card_le_one.mp h1.le _ hd _ hb⟩⟩
  choose! f hf hg hu using he
  rw [priceBad,mul_sum]
  refine sum_le_sum_of_injOn f ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro a ha b hb h
    rw [hu _ ha,hu _ hb,h]
  · intro a ha
    obtain ⟨u,h,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨hf _ h,hg _ h⟩
  · intro u h
    have hp := J.positive (hf _ h)
    have h0 := J.pos.trans J.order
    rw [hu _ h,card_singleton,pow_one,mass,product,prod_singleton,mul_comm]
    have h1 : (J.Y:ℝ) ≤ J.R := Nat.cast_le.mpr J.order.le
    have ht : f {f u} = f u := congrArg f (hu _ h).symm
    rw [ht]
    refine mul_le_mul_of_nonneg_left ?_ hz
    field_simp
    exact h1

def rareWeight (N : ℕ) (z : ℝ) :=
  ∑ u ∈ words J.Y J.R with rare N J u, mass J.Y J.R u * z^u.card

theorem rare_bound (hz : 0 ≤ z) (ht : z*binMass J.Y J.R ≤ 1) :
    J.rareWeight N z ≤ z * priceBad N J + 3 * (z*binMass J.Y J.R)^2 := by
  refine (sum_exclude (words J.Y J.R) (fun u => u.card = 1 ∧ rare N J u)
    (fun u : Finset ℕ => 2 ≤ u.card) (rare N J) ?_
    (fun u => mass J.Y J.R u * z^u.card) (fun _ _ => mul_nonneg (mass_nonneg ..) (by positivity))).trans
    (add_le_add (J.single_price hz) (J.multi_price hz ht))
  intro u _ h
  by_cases h1 : 2 ≤ u.card
  · exact Or.inr h1
  obtain ⟨_,_,ha,_⟩ := h.resolve_left h1
  have h0 := card_pos.mpr (show u.Nonempty from ⟨_,ha⟩)
  exact Or.inl ⟨by omega,h⟩

end Slot


end

end Paper
end PierceResidues
