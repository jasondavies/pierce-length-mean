module

public import PierceWordMap

/-!
# Sums indexed by the compressed records

Replace the square roots of Gram forms by Euclidean norms and sum over
total removed factors at each histogram. Both signs of a word have the
same record.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset ZMod AddChar
open scoped Classical ComplexConjugate

noncomputable section

variable {A Y C B n N D : ℕ} {K : Finset (Finset ℕ)} {E : ℝ}

def deltaWord (B n Y : ℕ) (u : Finset ℕ) : Space B :=
  wave B (residue n u) - wave B (second n Y u)

def wordCoeff (ω : Weight N) (A C : ℕ) (u : Finset ℕ) : ℂ :=
  (mass A C u : ℂ) * ω (product u)

def deltaSum (B n Y : ℕ) (K : Finset (Finset ℕ)) (z : WordTest) : Space B :=
  ∑ u ∈ K, z u • deltaWord B n Y u

theorem terms_image (n D : ℕ) (K : Finset (Finset ℕ)) :
    (terms K).image (records D n) = K.image (record n D) := by
  ext k
  constructor
  · intro h
    obtain ⟨i, hm, rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ (mem_product.mp hm).1
  · intro h
    obtain ⟨i, hm, rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨(i,true), mem_product.mpr ⟨hm, mem_univ _⟩, rfl⟩

theorem terms_record (ω : Weight N) (B D n A Y C : ℕ) (K : Finset (Finset ℕ))
    (k : Record) :
    synthesis B ((terms K).filter (fun i => records D n i = k)) (cells n Y) (coeffs ω A C) =
      deltaSum B n Y (K.filter (fun u => record n D u = k)) (wordCoeff ω A C) := by
  have eq : (terms K).filter (fun i => records D n i = k) =
      terms (K.filter fun u => record n D u = k) := by
    ext i
    rw [mem_filter, terms, mem_product, terms, mem_product, mem_filter]
    simp [records]
  rw [eq, synthesis, terms, sum_product, deltaSum]
  refine sum_congr rfl fun u _ => ?_
  simp [coeffs, cells, wordCoeff, deltaWord, sub_eq_add_neg, add_comm]

theorem pair_norm_eq (ω : Weight N) (D Y : ℕ) (hn : 0 < n) (ha : 1 ≤ A)
    (hs : K ⊆ words A C) (hb : ∀ u ∈ K, product u ≤ B) :
    pairNorm ω D n A Y C K =
      ∑ k ∈ K.image (record n D),
        ‖deltaSum B n Y (K.filter (fun u => record n D u = k)) (wordCoeff ω A C)‖ := by
  rw [pairNorm, familyNorm, terms_image]
  refine sum_congr rfl fun k _ => ?_
  rw [← terms_record]
  symm
  refine synthesis_norm _ _ _ fun i hi => ?_
  have a := (mem_filter.mp hi).1
  have h := terms_admissible hn ha hs Y a
  exact ⟨h.2.1, h.2.2.2.trans ((Nat.div_le_self _ _).trans (hb _ (mem_product.mp a).1))⟩

def deltaCost (B n Y : ℕ) (K : Finset (Finset ℕ)) (z : WordTest) :=
  ∑ r ∈ n.divisors, ‖deltaSum B n Y (K.filter (fun u => gain n u = r)) z‖

theorem deltaSum_empty (B n Y : ℕ) (z : WordTest) : deltaSum B n Y ∅ z = 0 := by
  simp [deltaSum]

theorem pair_cost_eq (ω : Weight N) (D Y : ℕ) (hn : 0 < n) (ha : 1 ≤ A)
    (hs : K ⊆ words A C) (hb : ∀ u ∈ K, product u ≤ B) :
    pairNorm ω D n A Y C K =
      ∑ k ∈ K.image (hist D), deltaCost B n Y (K.filter (fun u => hist D u = k))
        (wordCoeff ω A C) := by
  rw [pair_norm_eq ω D Y hn ha hs hb]
  have sub : K.image (record n D) ⊆ (K.image (hist D)) ×ˢ n.divisors := by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    exact mem_product.mpr ⟨mem_image_of_mem _ hu, Nat.mem_divisors.mpr ⟨gain_dvd n u,hn.ne'⟩⟩
  rw [sum_subset sub, sum_product]
  · refine sum_congr rfl fun k _ => sum_congr rfl fun r _ => ?_
    rw [filter_filter]
    simp only [record, Prod.mk.injEq, gain]
    congr 2
  · intro k _ h
    have e : K.filter (fun u => record n D u = k) = ∅ :=
      filter_eq_empty_iff.mpr fun u hu hk => h (mem_image.mpr ⟨u,hu,hk⟩)
    rw [e, deltaSum_empty, norm_zero]


theorem deltaCost_nonneg (B n Y : ℕ) (s : Finset (Finset ℕ)) (z : WordTest) :
    0 ≤ deltaCost B n Y s z := sum_nonneg fun _ _ => norm_nonneg _

theorem deltaCost_sum {ι : Type*} (t : Finset ι) (s : Finset (Finset ℕ))
    (z : ι → WordTest) (B n Y : ℕ) :
    deltaCost B n Y s (fun u => ∑ i ∈ t, z i u) ≤ ∑ i ∈ t, deltaCost B n Y s (z i) := by
  unfold deltaCost
  rw [sum_comm (s := t)]
  refine sum_le_sum fun r _ => ?_
  simp only [deltaSum, sum_smul]
  rw [sum_comm]
  exact norm_sum_le _ _

theorem deltaCost_smul (s : Finset (Finset ℕ)) (z : WordTest) (B n Y : ℕ) (c : ℂ) :
    deltaCost B n Y s (fun u => c * z u) = ‖c‖ * deltaCost B n Y s z := by
  simp only [deltaCost, deltaSum, mul_smul, ← smul_sum, norm_smul, mul_sum]

theorem deltaCost_congr (B n Y : ℕ) {f g : WordTest} (h : ∀ u ∈ K, f u = g u) :
    deltaCost B n Y K f = deltaCost B n Y K g := by
  unfold deltaCost deltaSum
  exact sum_congr rfl fun _ _ => congrArg norm (sum_congr rfl fun _ hu => by
    rw [h _ (mem_filter.mp hu).1])

theorem deltaCost_filter (s : Finset (Finset ℕ)) (p : Finset ℕ → Prop) [DecidablePred p]
    (z : WordTest) (B n Y : ℕ) :
    deltaCost B n Y (s.filter p) z =
      deltaCost B n Y s (fun u => if p u then z u else 0) := by
  unfold deltaCost deltaSum
  refine sum_congr rfl fun r _ => ?_
  rw [filter_comm, sum_filter]
  simp only [ite_smul, zero_smul]

end

end Paper
end PierceResidues
