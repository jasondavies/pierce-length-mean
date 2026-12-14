module

public import PierceExactRun

/-!
# Positive sums of residue classes dominate every subfamily
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

open scoped ComplexConjugate

theorem synthesis_mono {s t : Finset ι} {x : ι → Cell} {c : ι → ℂ} {w : ι → ℝ}
    (hs : s ⊆ t) (hx : ∀ i ∈ t, 0 < (x i).modulus ∧ (x i).modulus ≤ B)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i ∈ s, ‖c i‖ ≤ w i) :
    ‖synthesis B s x c‖ ≤ ‖synthesis B t x (fun i => w i)‖ := by
  rw [synthesis_norm _ _ _ (fun i hi => hx i (hs hi)),synthesis_norm _ _ _ hx,
    residueNorm,residueNorm]
  apply sqrt_le_sqrt
  have he : gram t x (fun i => w i) =
      ∑ i ∈ t, ∑ j ∈ t, w i*w j * overlap (x i) (x j) := by simp [gram]
  rw [he]
  have hn (i j : ι) : 0 ≤ w i*w j * overlap (x i) (x j) :=
    mul_nonneg (mul_nonneg (hw _) (hw _)) (Nat.cast_nonneg _)
  refine le_trans (b := ∑ i ∈ s, ∑ j ∈ s, w i*w j * overlap (x i) (x j))
    (sum_le_sum fun i hi => sum_le_sum fun j hj => ?_) ?_
  · refine mul_le_mul_of_nonneg_right ((Complex.re_le_norm _).trans ?_) (Nat.cast_nonneg _)
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (hc _ hi) (hc _ hj) (norm_nonneg _) (hw _)
  · exact (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg hs
      (fun j _ _ => hn i j)).trans (sum_le_sum_of_subset_of_nonneg hs
        fun _ _ _ => sum_nonneg fun _ _ => hn ..)

def acceptedSet (A C n : ℕ) (P : Gate) := (words A C).filter (P n)

theorem ship_initial (hn : 0 < n) (B : ℕ) (u : Finset ℕ) (P : ℕ → Prop) :
    ship n B u P (initialState hn B) =
    if P n then pin (landed (rootDiv hn) u) (wave B (residue n u)) else 0 := by
  rw [initialState,ship_pin,show residual (rootDiv hn) = n by simp [residual,rootDiv],
    word_uniform hn]

theorem batch_initial (hn : 0 < n) (B : ℕ) (q : ℕ → ℂ) (ω : Weight N) (A C : ℕ) (P : Gate) :
    batch n B q ω A C P (initialState hn B) =
    ∑ u ∈ acceptedSet A C n P,
      colour q ω A C u • pin (landed (rootDiv hn) u) (wave B (residue n u)) := by
  rw [batch_formula,acceptedSet,sum_filter]
  simp only [ship_initial,smul_ite,smul_zero]

theorem batch_component (hn : 0 < n) (B : ℕ) (q : ℕ → ℂ) (ω : Weight N) (A C : ℕ)
    (P : Gate) (r : Div n) :
    batch n B q ω A C P (initialState hn B) r =
      synthesis B ((acceptedSet A C n P).filter (fun u => gain n u = r.val))
        (residue n) (colour q ω A C) := by
  rw [batch_initial,Finset.sum_apply,synthesis,sum_filter]
  refine sum_congr rfl fun u _ => ?_
  rw [Pi.smul_apply,pin,smul_ite,smul_zero,← landed_start hn]
  simp only [Subtype.val_inj]

theorem positive_colour (N A C : ℕ) (u : Finset ℕ) :
    colour (fun _ => 1) (trivialWeight N) A C u = (mass A C u:ℂ) := by
  simp [colour,wordCoeff,trivialWeight]

theorem batch_mono (hn : 0 < n) (ha : 0 < A) (ω : Weight N)
    {q : ℕ → ℂ} (hq : ∀ a, ‖q a‖ ≤ 1) {P S : Gate}
    (hs : ∀ u ∈ words A C, P n u → S n u)
    (hb : ∀ u ∈ words A C, S n u → product u ≤ B) (r : Div n) :
    ‖batch n B q ω A C P (initialState hn B) r‖ ≤
    ‖batch n B (fun _ => 1) (trivialWeight N) A C S (initialState hn B) r‖ := by
  rw [batch_component,batch_component]
  have eq : colour (fun _ => 1) (trivialWeight N) A C = (fun u => (mass A C u:ℂ)) :=
    funext (positive_colour N A C)
  rw [eq]
  refine synthesis_mono (filter_subset_filter _ ?_) ?_ (mass_nonneg A C) ?_
  · intro u hu
    obtain ⟨hu,h⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hu,hs _ hu h⟩
  · intro u hu
    obtain ⟨hu,h⟩ := mem_filter.mp (mem_filter.mp hu).1
    exact ⟨residue_pos _ (product_pos (words_sub ha hu)),(Nat.div_le_self ..).trans (hb u hu h)⟩
  · exact fun u hu => colour_abs hq ω ha (mem_filter.mp (mem_filter.mp hu).1).1


end

end Paper
end PierceResidues
