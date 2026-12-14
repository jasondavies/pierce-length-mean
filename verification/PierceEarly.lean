module

public import PierceInitialNorm
public import PierceRecords

/-!
# The initial word estimate (Lemma 5.1)
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {ι κ μ : Type*} [DecidableEq μ] {B n j R : ℕ} {V : ℝ}
  {K : Finset (Finset ℕ)} {c : WordTest}

theorem coarsen {E : Type*} [NormedAddCommGroup E] [DecidableEq κ] (s : Finset ι)
    (t : Finset κ) (T : Finset μ) (f : ι → κ) (g : ι → μ) (h : κ → μ)
    (hf : ∀ i ∈ s, f i ∈ t) (hg : ∀ i ∈ s, h (f i) = g i) (v : ι → E) :
    ∑ k ∈ T, ‖∑ i ∈ s with g i = k, v i‖ ≤
      ∑ l ∈ t, ‖∑ i ∈ s with f i = l, v i‖ := by
  let r (l : κ) := ‖∑ i ∈ s with f i = l, v i‖
  calc
    _ ≤ ∑ k ∈ T, ∑ l ∈ t with h l = k, r l := by
      refine sum_le_sum fun k _ => ?_
      have mt : ∀ i ∈ s.filter (fun i => g i = k), f i ∈ t.filter (fun l => h l = k) := by
        intro i hi
        obtain ⟨hi,he⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hf i hi,(hg i hi).trans he⟩
      rw [← sum_fiberwise_of_maps_to mt]
      refine (norm_sum_le ..).trans (sum_le_sum fun l hl => ?_)
      have e : (s.filter (fun i => g i = k)).filter (fun i => f i = l) =
          s.filter (fun i => f i = l) := by
        ext i
        simp only [mem_filter]
        exact ⟨fun z => ⟨z.1.1,z.2⟩, fun z =>
          ⟨⟨z.1,by rw [← hg _ z.1, z.2, (mem_filter.mp hl).2]⟩,z.2⟩⟩
      rw [e]
    _ = ∑ l ∈ t with h l ∈ T, r l := by
      simp only [sum_filter]
      rw [sum_comm]
      simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => norm_nonneg _)

theorem listed_inj : Function.Injective listed := by
  intro u v h
  rw [← listed_set u, ← listed_set v, h]

theorem listed_tau (u : Finset ℕ) : divisorCost (listed u) = ∏ a ∈ u, tau a := by
  have h : (listed u).Nodup := sort_nodup _ _
  rw [divisorCost, ← List.prod_toFinset _ h, listed_set]

theorem listed_length (u : Finset ℕ) : (listed u).length = u.card := length_sort _

def startCost (B n : ℕ) (K : Finset (Finset ℕ)) (c : WordTest) :=
  ∑ r ∈ n.divisors, ‖synthesis B (K.filter (fun u => gain n u = r)) (residue n) c‖

theorem initial_norm (hn : 0 < n) (hR : 1 ≤ R) (hV : 0 ≤ V) (hs : K ⊆ words 1 R)
    (hj : ∀ u ∈ K, u.card = j) (ht : ∀ u ∈ K, ∏ a ∈ u, tau a ≤ V)
    (hc : ∀ u ∈ K, ‖c u‖ ≤ mass 1 R u) (hb : ∀ u ∈ K, product u ≤ B) :
    startCost B n K c ≤ √V * (2 * (1 + log R)^3)^j := by
  let f (u : Finset ℕ) := removals n (listed u)
  let z (u : List ℕ) := c u.toFinset
  have hv : ∀ u ∈ K, Valid 1 R (listed u) := fun _ hu => listed_valid hR (hs hu)
  have hf : ∀ u ∈ K, f u ∈ pieces R j := by
    intro u hu
    rw [← hj _ hu, ← listed_length]
    exact removals_mem le_rfl (hv _ hu) _
  have hg : ∀ u ∈ K, (f u).prod = gain n u := by
    intro u _
    unfold f
    rw [removals_prod hn, listed_product]
    rfl
  refine le_trans (coarsen K (pieces R j) n.divisors f (gain n) List.prod hf hg
    (fun u => c u • wave B (residue n u))) ?_
  refine le_trans ?_ (prefix_bound (c := z) (S := K.image listed) (j := j) (B := B)
    hn hR hV ?_ ?_)
  · unfold prefixCost
    refine sum_le_sum fun l _ => le_of_eq (congrArg norm ?_)
    rw [synthesis]
    refine sum_bij (fun u _ => listed u) ?_ (fun _ _ _ _ e => listed_inj e) ?_ ?_
    · intro u hu
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩
    · intro u hu
      obtain ⟨hu,he⟩ := mem_filter.mp hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      exact ⟨v,mem_filter.mpr ⟨hv,he⟩,rfl⟩
    · intro u _
      simp only [z, listed_set, classAt, listed_product]
      rfl
  · intro v hv'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv'
    rw [listed_length, listed_tau, listed_product]
    refine ⟨hv _ hu, hj u hu, ht u hu, ?_⟩
    simpa only [z, listed_set, mass, Nat.cast_one] using hc u hu
  · intro v hv'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv'
    rw [listed_product]
    exact (Nat.div_le_self ..).trans (hb u hu)

end

end Paper
end PierceResidues
