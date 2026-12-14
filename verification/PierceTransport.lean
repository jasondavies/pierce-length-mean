module

public import PierceTheorems

/-!
# Completing a partial coupling by the product of the residual laws
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {α β κ : Type*} {s : Finset α} {t : Finset β} {p : α → ℝ} {q : β → ℝ}
  {f : α → κ} {g : β → κ} {i : α} {j : β} {E : ℝ} {H : α → β → ℝ}

structure Distribution (s : Finset α) (p : α → ℝ) : Prop where
  positive : ∀ i ∈ s, 0 < p i
  total : ∑ i ∈ s, p i = 1

structure Coupling (s : Finset α) (t : Finset β) (p : α → ℝ) (q : β → ℝ)
    (H : α → β → ℝ) : Prop where
  nonneg : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ H i j
  rows : ∀ i ∈ s, ∑ j ∈ t, H i j = p i
  columns : ∀ j ∈ t, ∑ i ∈ s, H i j = q j

theorem Distribution.complete (hp : Distribution s p) (hq : Distribution t q)
    (h0 : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ H i j) (hl : ∀ i ∈ s, ∑ j ∈ t, H i j ≤ p i)
    (hr : ∀ j ∈ t, ∑ i ∈ s, H i j ≤ q j) :
    ∃ K, Coupling s t p q K ∧ ∀ i ∈ s, ∀ j ∈ t, H i j ≤ K i j := by
  let L i := p i - ∑ j ∈ t, H i j
  let R j := q j - ∑ i ∈ s, H i j
  let d := ∑ i ∈ s, L i
  have hd : ∑ j ∈ t, R j = d := by
    unfold R d L
    rw [sum_sub_distrib,sum_sub_distrib,hp.total,hq.total,sum_comm (s := s)]
  have hL (i : α) (hi : i ∈ s) : 0 ≤ L i := sub_nonneg.mpr (hl _ hi)
  have hR (j : β) (hj : j ∈ t) : 0 ≤ R j := sub_nonneg.mpr (hr _ hj)
  have hn : 0 ≤ d := sum_nonneg hL
  let K i j := H i j + L i * R j / d
  have hk (i : α) (hi : i ∈ s) (j : β) (hj : j ∈ t) : H i j ≤ K i j :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (hL _ hi) (hR _ hj)) hn)
  refine ⟨K,⟨fun i hi j hj => (h0 i hi j hj).trans (hk i hi j hj),?_,?_⟩,hk⟩
  · intro i hi
    unfold K
    rw [sum_add_distrib,← sum_div,← mul_sum,hd]
    have he : L i*d/d = L i := by
      rcases eq_or_ne d 0 with h|h
      · have h' : L i = 0 := (sum_eq_zero_iff_of_nonneg hL).mp h i hi
        rw [h',zero_mul,zero_div]
      exact mul_div_cancel_right₀ _ h
    rw [he]
    unfold L
    ring
  · intro j hj
    unfold K
    rw [sum_add_distrib,← sum_div,← sum_mul,mul_comm _ (R j)]
    have he : R j*d/d = R j := by
      rcases eq_or_ne d 0 with h|h
      · have h' := (sum_eq_zero_iff_of_nonneg hR).mp (hd.trans h) j hj
        rw [h',zero_mul,zero_div]
      exact mul_div_cancel_right₀ _ h
    rw [he]
    unfold R
    ring

def eventMass (s : Finset α) (t : Finset β) (H : α → β → ℝ) (P : α → β → Prop) :=
  ∑ i ∈ s, ∑ j ∈ t with P i j, H i j

theorem Coupling.mono (h : Coupling s t p q H) {P Q : α → β → Prop}
    (he : ∀ i ∈ s, ∀ j ∈ t, P i j → Q i j) :
    eventMass s t H P ≤ eventMass s t H Q := by
  exact sum_le_sum fun i hi => sum_le_sum_of_subset_of_nonneg (fun j hj => mem_filter.mpr
    ⟨(mem_filter.mp hj).1,he i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2⟩) (fun j hj _ => h.nonneg i hi j (mem_filter.mp hj).1)

theorem Coupling.union (h : Coupling s t p q H) (P Q : α → β → Prop) :
    eventMass s t H (fun i j => P i j ∨ Q i j) ≤ eventMass s t H P + eventMass s t H Q := by
  simp only [eventMass,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  have := h.nonneg i hi j hj
  split_ifs <;> grind

theorem Coupling.right_event (h : Coupling s t p q H) (Q : β → Prop) :
    eventMass s t H (fun _ j => Q j) = ∑ j ∈ t with Q j, q j := by
  rw [eventMass,sum_comm]
  exact sum_congr rfl fun j hj => h.columns j (mem_filter.mp hj).1


end

end Paper
end PierceResidues
