module

public import PiercePerturb

/-!
# Adding low estimates and averaging them over bins
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {ι : Type*} {B d j k : ℕ} {T ξ σ b M : ℝ} {f : ι → Space B}
  {s : Finset ι} {a c : ι → ℝ}

theorem seedSize_sum (j : ℕ) (s : Finset ι) (a c : ι → ℝ) :
    seedSize j (∑ i ∈ s, a i) (∑ i ∈ s, c i) = ∑ i ∈ s, seedSize j (a i) (c i) := by
  unfold seedSize
  split <;> rfl

theorem idealRun_sum (U : ℕ → Ideal T) (k : ℕ) (s : Finset ι) (F : ι → Space B) :
    idealRun U (∑ i ∈ s, F i) k = ∑ i ∈ s, idealRun U (F i) k := by
  obtain ⟨L,he⟩ := idealRun_linear (B := B) U k
  simp only [← he, map_sum]

theorem envelope.sum {w : ℕ → ℝ} (h : ∀ i ∈ s, envelope w (f i) (a i)) :
    envelope w (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  intro d hd x
  rw [row_sum, mul_sum]
  exact (norm_sum_le ..).trans (sum_le_sum fun i hi => h i hi d hd x)

theorem envelope.mono {w : ℕ → ℝ} {F : Space B} (h : envelope w F b) (hw : ∀ d, 0 ≤ w d)
    (he : b ≤ M) : envelope w F M := fun d hd x =>
  (h d hd x).trans (mul_le_mul_of_nonneg_left he (div_nonneg (hw d) (Nat.cast_nonneg d)))

theorem LowFit.sum (h : ∀ i ∈ s, LowFit ξ T σ j (f i) (a i) (c i)) :
    LowFit ξ T σ j (∑ i ∈ s, f i) (∑ i ∈ s, a i) (∑ i ∈ s, c i) := by
  choose! u v he hu hv using h
  refine ⟨∑ i ∈ s, u i, ∑ i ∈ s, v i,?_,⟨?_,?_⟩,⟨?_⟩⟩
  · rw [← sum_add_distrib]
    exact sum_congr rfl he
  · intro U k
    rw [idealRun_sum,mul_sum,mul_sum]
    exact (norm_sum_le ..).trans (sum_le_sum fun i hi => (hu i hi).future U k)
  · intro U k hk
    rw [idealRun_sum,seedSize_sum,mul_sum]
    exact envelope.sum fun i hi => (hu i hi).refined U k hk
  · intro U k
    rw [idealRun_sum,mul_sum,mul_sum]
    exact (norm_sum_le ..).trans (sum_le_sum fun i hi => (hv i hi).future U k)

theorem LowFit.average {z : ι → ℂ} (hz : Blend s z) (hp : 0 ≤ σ) (hm : 0 ≤ M) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, LowFit ξ T σ j (f i) M b) :
    LowFit ξ T σ j (∑ i ∈ s, z i • f i) M b := by
  choose! u v he hu hv using h
  refine ⟨∑ i ∈ s, z i • u i, ∑ i ∈ s, z i • v i,?_,⟨?_,?_⟩,⟨?_⟩⟩
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [he i hi,smul_add]
  · intro U k
    rw [idealRun_sum]
    simp only [ideal_smul]
    refine (norm_sum_le ..).trans ?_
    simp only [norm_smul]
    exact hz.sum_bound (mul_nonneg (growth_pos ..).le (by positivity))
      fun i hi => (hu i hi).future U k
  · intro U k hk
    rw [idealRun_sum]
    simp only [ideal_smul]
    have hh := envelope.sum (s := s) (fun i hi => ((hu i hi).refined U k hk).smul (z i))
    exact hh.mono (profile_nonneg _) (hz.sum_bound (by
      unfold seedSize
      split <;> positivity) fun _ _ => le_rfl)
  · intro U k
    rw [idealRun_sum]
    simp only [ideal_smul]
    refine (norm_sum_le ..).trans ?_
    simp only [norm_smul]
    have := growth_pos T (-0.004*ξ)
    exact hz.sum_bound (by positivity) fun i hi => (hv i hi).future U k

theorem LowFit.zero (B j : ℕ) (ξ T : ℝ) (hp : 0 ≤ σ) (hm : 0 ≤ M) (hb : 0 ≤ b) :
    LowFit ξ T σ j (0 : Space B) M b := by
  refine ⟨0,0,(add_zero _).symm,⟨?_,?_⟩,Defect.zero _ _ _ _ _ _ hp hm⟩
  · intro U k
    obtain ⟨L,e⟩ := idealRun_linear (B := B) U k
    rw [← e,map_zero,norm_zero]
    exact mul_nonneg (growth_pos ..).le (by positivity)
  · intro U k _ d _ v
    obtain ⟨L,e⟩ := idealRun_linear (B := B) U k
    rw [← e,map_zero,row_zero,norm_zero]
    exact mul_nonneg (div_nonneg (profile_nonneg ..) (by positivity))
      (by unfold seedSize; split <;> positivity)

end

end Paper
end PierceResidues
