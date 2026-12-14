module

public import PierceRealTrace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The independent word law as Lebesgue measure of real Pierce cylinders
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


variable {l : List ℕ} {x y : ℝ}

def realCylinder (C : ℕ) (l : List ℕ) := {x : ℝ | ∃ y, RealTrace C x l y}

theorem cylinder_interval (ha : 1 ≤ A) (hc : A ≤ C) (hl : Valid A C l) :
    ∃ b c : ℝ, realCylinder C l = Set.Ioo b c ∧ c-b = 1/((C:ℝ)*l.prod) := by
  induction l generalizing A with
  | nil =>
    refine ⟨0,1/(C:ℝ),?_,by simp⟩
    ext x
    simp [realCylinder,RealTrace]
  | cons a l ih =>
    have h := (mem_Ico.mp (valid_mem hl List.mem_cons_self)).2
    rw [Valid] at hl
    obtain ⟨b,c,he,hg⟩ := ih (Nat.succ_pos _) h hl.2
    have hp : 0 < a := ha.trans hl.1
    have hp' : 0 < (a:ℝ) := by positivity
    have hC : 0 < C := ha.trans hc
    have hP := hl.2.prod_pos (Nat.succ_pos _)
    refine ⟨(1-c)/a,(1-b)/a,?_,?_⟩
    · ext x
      rw [Set.mem_Ioo,div_lt_iff₀ hp',lt_div_iff₀ hp']
      have hm : 1-a*x ∈ realCylinder C l ↔ 1-c < x*a ∧ x*a < 1-b := by
        rw [he,Set.mem_Ioo]
        constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
      rw [← hm]
      constructor
      · rintro ⟨y,hy⟩
        rw [RealTrace] at hy
        exact ⟨y,hy.2.2⟩
      rintro ⟨y,hy⟩
      obtain ⟨h1,h2,h3⟩ := hy.inverse (Nat.succ_pos _) hl.2
      have e : x = inverseReal (a::l) y := by
        rw [inverseReal,eq_div_iff hp'.ne']
        linarith
      rw [e]
      exact ⟨y,(inverseReal_trace (show Valid A C (a::l) from hl) ha h2 h3).2.2⟩
    rw [← sub_div,show 1-b-(1-c) = c-b by ring,hg,List.prod_cons,Nat.cast_mul]
    ring

theorem real_law (ha : 1 ≤ A) (hc : A ≤ C) (hu : u ∈ words A C) :
    (A:ℝ)*MeasureTheory.volume.real (realCylinder C (listed u)) = mass A C u := by
  obtain ⟨b,c,h1,h2⟩ := cylinder_interval ha hc (listed_valid hc hu)
  rw [listed_product] at h2
  have h3 : b ≤ c := sub_nonneg.mp (le_trans (by positivity) h2.ge)
  rw [h1,Real.volume_real_Ioo_of_le h3,h2,mass]
  ring

theorem cylinder_union (ha : 1 ≤ A) (hc : A ≤ C) :
    (A:ℝ)*MeasureTheory.volume.real
      (⋃ u ∈ words A C, realCylinder C (listed u)) = 1 := by
  let f := fun u => realCylinder C (listed u)
  have hd : (words A C : Set (Finset ℕ)).PairwiseDisjoint f := by
    refine Set.pairwiseDisjoint_iff.mpr fun u _ v _ h => ?_
    obtain ⟨x,⟨y,hy⟩,z,hz⟩ := h
    exact listed_inj (hy.unique hz).1
  have hm (u : Finset ℕ) (hu : u ∈ words A C) : MeasurableSet (f u) ∧
      MeasureTheory.volume (f u) ≠ ⊤ := by
    obtain ⟨b,c,he,_⟩ := cylinder_interval ha hc (listed_valid hc hu)
    unfold f
    rw [he,Real.volume_Ioo]
    exact ⟨measurableSet_Ioo,by finiteness⟩
  rw [MeasureTheory.measureReal_biUnion_finset hd (fun _ h => (hm _ h).1)
    (fun _ h => (hm _ h).2),mul_sum]
  exact (sum_congr rfl fun _ h => real_law ha hc h).trans (mass_sum ha hc)


end

end Paper
end PierceResidues
