module

public import PierceEdges

/-!
# Ordered averages over disjoint digit intervals
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B : ℕ} {ξ T : ℝ}

/-- Gaps are allowed. Only bins completed at the given cutoff are used. -/
structure Window (ξ T : ℝ) where
  A : ℕ
  C : ℕ
  pos : 0 < A
  order : A ≤ C
  top : log C ≤ T
  bins : Finset (Slot ξ T)
  inside : ∀ J ∈ bins, A ≤ J.Y ∧ J.R ≤ C
  sep : (bins : Set (Slot ξ T)).PairwiseDisjoint (fun J => J.all)
  z : ℕ → ℂ
  size : ∀ a, ‖z a‖ ≤ 1

namespace Window

variable (W : Window ξ T) {J : Slot ξ T}

def ready (R : ℕ) := W.bins.filter fun J => J.R ≤ R ∧ R ≤ W.C
def useAt (R : ℕ) := (W.ready R).biUnion fun J => J.packet.digits
def start (a : ℕ) := ∑ J ∈ W.bins, if a ∈ J.all then J.Y else 0

theorem unique (hJ : J ∈ W.bins) (ha : a ∈ J.all) {K : Slot ξ T}
    (hK : K ∈ W.bins) (hk : a ∈ K.all) : J = K := by
  by_contra hn
  exact disjoint_left.mp (W.sep hJ hK hn) ha hk

theorem start_eq (hJ : J ∈ W.bins) (ha : a ∈ J.all) : W.start a = J.Y := by
  unfold start
  rw [sum_eq_single_of_mem J hJ,ite_eq_left ha]
  intro K hk hn
  exact ite_eq_right fun h => hn (W.unique hk h hJ ha)

theorem start_le (a : ℕ) : W.start a ≤ a := by
  by_cases h : ∃ J ∈ W.bins, a ∈ J.all
  · obtain ⟨J,hj,ha⟩ := h
    rw [W.start_eq hj ha]
    exact (mem_Ico.mp ha).1
  simp only [start, sum_eq_zero (fun J hj => ite_eq_right (fun ha => h ⟨J,hj,ha⟩)),zero_le]

theorem mem_use (ha : a ∈ W.useAt R) :
    0 < a ∧ a < R ∧ R ≤ W.C ∧ regular ξ T a ∧ 0.9*T ≤ log (W.start a) := by
  obtain ⟨J,hj,ha⟩ := mem_biUnion.mp ha
  obtain ⟨hj,hr,ht⟩ := mem_filter.mp hj
  obtain ⟨ha,hp⟩ := mem_filter.mp ha
  rw [W.start_eq hj ha]
  exact ⟨J.positive ha,lt_of_lt_of_le (mem_Ico.mp ha).2 hr,ht,hp,J.start⟩

def pulse (R a : ℕ) : ℂ := if a ∈ W.useAt R then
  W.z (W.start a) * ((W.start a:ℝ) / (a * (R:ℝ)) : ℝ) else 0

theorem pulse_le (R a : ℕ) : ‖W.pulse R a‖ ≤ 1 / (R:ℝ) := by
  unfold pulse
  split
  next ha =>
    have hp := (W.mem_use ha).1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      ← div_div]
    exact (mul_le_of_le_one_left (by positivity) (W.size _)).trans
      (div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr
        (Nat.cast_le.mpr (W.start_le a))) (by positivity))
  next => rw [norm_zero]; positivity

def coeff (R : ℕ) (J : Slot ξ T) : ℂ :=
  W.z J.Y * ((J.Y:ℝ)*binMass J.Y J.R/R:ℝ)

theorem coeff_eq (hj : J ∈ W.ready R) (ha : a ∈ J.packet.digits) :
    W.coeff R J * (J.w a:ℂ) = W.pulse R a := by
  have hm : a ∈ W.useAt R := mem_biUnion.mpr ⟨J,hj,ha⟩
  rw [pulse,ite_eq_left hm,W.start_eq (mem_filter.mp hj).1 (mem_filter.mp ha).1,
    coeff, Slot.w,mul_assoc,← Complex.ofReal_mul]
  have := J.mass_pos
  congr 2
  field_simp

theorem coeff_le (J : Slot ξ T) (R : ℕ) :
    ‖W.coeff R J‖ ≤ (J.all.card:ℝ) / R := by
  have := J.mass_pos
  rw [coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (by positivity) (W.size _)).trans
    (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [binMass,mul_sum]
  refine le_trans (b := ∑ _ ∈ J.all, (1:ℝ)) (sum_le_sum fun a ha => ?_) (by simp)
  rw [mul_one_div]
  exact (div_le_one (Nat.cast_pos.mpr (J.positive ha))).mpr (Nat.cast_le.mpr (mem_Ico.mp ha).1)

theorem disjoint (R : ℕ) :
    (W.ready R : Set (Slot ξ T)).PairwiseDisjoint (fun J => J.all) :=
  fun _ hj _ hk hn => W.sep (mem_filter.mp hj).1 (mem_filter.mp hk).1 hn

theorem blend (R : ℕ) : Blend (W.ready R) (W.coeff R) := by
  constructor
  refine le_trans (sum_le_sum fun J _ => W.coeff_le J R) ?_
  rw [← sum_div, ← Nat.cast_sum,← card_biUnion (W.disjoint R)]
  refine le_trans (b := (R:ℝ)/R) (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_)
    (by positivity)) (div_self_le_one _)
  refine le_trans (card_le_card (t := range R) ?_) (card_range _).le
  intro a ha
  obtain ⟨J,hj,ha⟩ := mem_biUnion.mp ha
  exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp ha).2 (mem_filter.mp hj).2.1)

end Window


end

end Paper
end PierceResidues
