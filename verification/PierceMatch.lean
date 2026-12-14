module

public import PierceTransport

/-!
# Coupling two finite laws at the common mass of each record
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {α β κ : Type*} {s : Finset α} {t : Finset β} {p : α → ℝ} {q : β → ℝ}
  {f : α → κ} {g : β → κ} {i : α} {j : β} {E : ℝ} {H : α → β → ℝ}

def fibre (s : Finset α) (p : α → ℝ) (f : α → κ) (r : κ) :=
  ∑ i ∈ s with f i = r, p i

theorem Distribution.within (hp : Distribution s p) (f : α → κ) (hi : i ∈ s) :
    0 < fibre s p f (f i) :=
  (hp.positive _ hi).trans_le (single_le_sum
    (fun i hi => (hp.positive i (mem_filter.mp hi).1).le) (mem_filter.mpr ⟨hi,rfl⟩))

theorem fibres {U : Finset κ} (hf : ∀ i ∈ s, f i ∈ U) (p : α → ℝ) (l : κ → ℝ) :
    ∑ i ∈ s, p i * l (f i) = ∑ r ∈ U, fibre s p f r * l r := by
  rw [← sum_fiberwise_of_maps_to hf]
  refine sum_congr rfl fun r _ => ?_
  rw [fibre,sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem Distribution.strict_couple (hp : Distribution s p) (hq : Distribution t q)
    (f : α → κ) (g : β → κ) (he : distanceLE (fun l => ∑ i ∈ s, p i * l (f i))
      (fun l => ∑ j ∈ t, q j * l (g j)) E) :
    ∃ H, Coupling s t p q H ∧ eventMass s t H (fun i j => f i ≠ g j) ≤ E := by
  let a := fibre s p f
  let b := fibre t q g
  let c r := min (a r) (b r)
  let U := s.image f ∪ t.image g
  have hf (i : α) (hi : i ∈ s) : f i ∈ U := mem_union_left _ (mem_image_of_mem _ hi)
  have hg (j : β) (hj : j ∈ t) : g j ∈ U := mem_union_right _ (mem_image_of_mem _ hj)
  have hu : 1 - (∑ r ∈ U, c r) ≤ E := by
    have hs : (fun l : κ → ℝ => ∑ i ∈ s, p i * l (f i)) =
        fun l => ∑ r ∈ U, a r * l r := funext (fibres hf p)
    have ht : (fun l : κ → ℝ => ∑ j ∈ t, q j * l (g j)) =
        fun l => ∑ r ∈ U, b r * l r := funext (fibres hg q)
    rw [hs,ht,distanceLE_iff] at he
    have e : ∑ r ∈ U, a r = 1 := (sum_fiberwise_of_maps_to hf p).trans hp.total
    rw [← e,← sum_sub_distrib]
    refine le_trans (sum_le_sum fun r _ => ?_) he
    unfold c
    rcases le_total (a r) (b r) with h|h
    · rw [min_eq_left h,sub_self]; exact abs_nonneg _
    rw [min_eq_right h]
    exact le_abs_self _
  have ha (r : κ) : 0 ≤ a r := sum_nonneg fun _ h => (hp.positive _ (mem_filter.mp h).1).le
  have hb (r : κ) : 0 ≤ b r := sum_nonneg fun _ h => (hq.positive _ (mem_filter.mp h).1).le
  let L i j := if f i = g j then p i * q j / max (a (f i)) (b (f i)) else 0
  have hL (i : α) (hi : i ∈ s) (j : β) (hj : j ∈ t) : 0 ≤ L i j :=
    ite_nonneg (div_nonneg (mul_nonneg (hp.positive _ hi).le (hq.positive _ hj).le)
      ((ha _).trans (le_max_left ..))) le_rfl
  have hl (i : α) : ∑ j ∈ t, L i j = p i * b (f i) / max (a (f i)) (b (f i)) := by
    unfold L
    rw [← sum_filter,← sum_div,← mul_sum]
    have he : t.filter (fun j => f i = g j) = t.filter (fun j => g j = f i) := by
      ext j
      simp only [mem_filter,eq_comm (a := f i)]
    rw [he]
    rfl
  have hr (j : β) : ∑ i ∈ s, L i j = a (g j) * q j / max (a (g j)) (b (g j)) := by
    unfold L
    rw [← sum_filter]
    conv_rhs => lhs; lhs; unfold a fibre
    rw [sum_mul,sum_div]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]
  have hl' (i : α) (hi : i ∈ s) : ∑ j ∈ t, L i j ≤ p i := by
    rw [hl,div_le_iff₀ ((hp.within f hi).trans_le (le_max_left ..))]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (hp.positive _ hi).le
  have hr' (j : β) (hj : j ∈ t) : ∑ i ∈ s, L i j ≤ q j := by
    rw [hr,div_le_iff₀ ((hq.within g hj).trans_le (le_max_right ..)),mul_comm (q j)]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (hq.positive _ hj).le
  obtain ⟨H,hH,hmono⟩ := hp.complete hq hL hl' hr'
  have hv : ∑ i ∈ s, ∑ j ∈ t, L i j = ∑ r ∈ U, c r := by
    let l r := b r / max (a r) (b r)
    refine (sum_congr rfl (fun i _ => (hl i).trans (mul_div_assoc _ _ _))).trans
      ((fibres hf p l).trans (sum_congr rfl fun r h => ?_))
    have hm : 0 < max (a r) (b r) := by
      rcases mem_union.mp h with h|h
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact (hp.within f hi).trans_le (le_max_left ..)
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (hq.within g hj).trans_le (le_max_right ..)
    change a r * (b r / max (a r) (b r)) = min (a r) (b r)
    rw [← mul_div_assoc,div_eq_iff hm.ne',min_mul_max]
  refine ⟨H,hH,le_trans ?_ hu⟩
  rw [← hv,← hp.total,← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← hH.rows i hi,sum_filter,← sum_sub_distrib]
  refine sum_le_sum fun j hj => ?_
  by_cases h : f i = g j
  · rw [ite_eq_right (not_not.mpr h)]
    exact sub_nonneg.mpr (hmono i hi j hj)
  simp [L,h]


end

end Paper
end PierceResidues
