module

public import PierceRecords

/-!
# Extracting histogram coefficients without integration

Apply a finite cyclic average to one cell at a time. The norm is summed
over the removed factors before taking the bound uniform in the phases.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset ZMod AddChar
open scoped Classical ComplexConjugate

noncomputable section

variable {A B C D Y n N : ℕ} {K : Finset (Finset ℕ)} {E : ℝ}

def cellWeight (D : ℕ) (z : ℕ → ℂ) (u : Finset ℕ) := ∏ a ∈ u, z (Nat.log D a)

theorem cellWeight_one (D : ℕ) (u : Finset ℕ) : cellWeight D (fun _ => 1) u = 1 := by
  simp [cellWeight]

theorem cellWeight_mul (D : ℕ) (z y : ℕ → ℂ) (u : Finset ℕ) :
    cellWeight D (fun i => z i * y i) u = cellWeight D z u * cellWeight D y u := by
  simp only [cellWeight, prod_mul_distrib]

theorem cellWeight_union (D : ℕ) (z : ℕ → ℂ) {u v : Finset ℕ} (h : Disjoint u v) :
    cellWeight D z (u ∪ v) = cellWeight D z u * cellWeight D z v :=
  prod_union h

def cellPhase (i : ℕ) (t : ZMod (C+1)) (j : ℕ) : ℂ :=
  if j = i then stdAddChar t else 1

theorem cellPhase_unit (i : ℕ) (t : ZMod (C+1)) (j : ℕ) : ‖cellPhase i t j‖ = 1 := by
  unfold cellPhase
  split <;> simp

theorem cellPhase_prod (D i : ℕ) (t : ZMod (C+1)) (u : Finset ℕ) :
    cellWeight D (cellPhase i t) u = stdAddChar ((hist D u i : ZMod (C+1)) * t) := by
  unfold cellWeight cellPhase
  rw [← prod_filter (fun a => Nat.log D a = i) (fun _ => stdAddChar t), prod_const, hist,
    ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

theorem hist_bounded (D : ℕ) {u : Finset ℕ} (h : u ∈ words A C) (i : ℕ) :
    hist D u i ≤ C := by
  refine (card_filter_le _ _).trans ((card_le_card (mem_words.mp h)).trans ?_)
  rw [Nat.card_Ico]
  omega

theorem hist_cut (D : ℕ) {u : Finset ℕ} (h : u ∈ words A C) {i : ℕ} (hi : C ≤ i) :
    hist D u i = 0 := by
  rw [hist, card_eq_zero, filter_eq_empty_iff]
  intro a ha
  exact ne_of_lt ((Nat.log_le_self _ _).trans_lt ((mem_Ico.mp (mem_words.mp h ha)).2.trans_le hi))

def rotation (k : ℕ) (t : ZMod (C+1)) : ℂ :=
  stdAddChar (-((k : ZMod (C+1))*t)) / (↑(C+1:ℕ):ℂ)

theorem hist_orth (D i : ℕ) {u : Finset ℕ} (hu : u ∈ words A C) {k : ℕ} (hk : k ≤ C) :
    (∑ t : ZMod (C+1), rotation k t * cellWeight D (cellPhase i t) u) =
      if hist D u i = k then 1 else 0 := by
  have a (t : ZMod (C+1)) : rotation k t * cellWeight D (cellPhase i t) u =
      stdAddChar (((hist D u i : ZMod (C+1)) - (k : ZMod (C+1)))*t) / (↑(C+1:ℕ):ℂ) := by
    rw [rotation, cellPhase_prod, div_mul_eq_mul_div, ← map_add_eq_mul, sub_mul, sub_eq_neg_add]
  have b : (hist D u i : ZMod (C+1)) = k ↔ hist D u i = k := by
    refine ⟨fun h => ?_, by intro h; rw [h]⟩
    simpa only [val_natCast_of_lt (Nat.lt_succ_of_le (hist_bounded D hu i)),
      val_natCast_of_lt (Nat.lt_succ_of_le hk)] using congrArg ZMod.val h
  simp only [a, ← sum_div, Fourier.orth, sub_eq_zero, b]
  split
  · exact div_self (by exact_mod_cast Nat.succ_ne_zero C)
  · exact zero_div _

theorem rotation_sum (C k : ℕ) : ∑ t : ZMod (C+1), ‖rotation k t‖ = 1 := by
  simp only [rotation, norm_div, Fourier.char_norm, Complex.norm_natCast, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul]
  have p : (↑(C+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp

def allPhases (B D n Y : ℕ) (K : Finset (Finset ℕ)) (f : WordTest) (E : ℝ) : Prop :=
  ∀ z : ℕ → ℂ, (∀ i, ‖z i‖ = 1) →
    deltaCost B n Y K (fun u => cellWeight D z u * f u) ≤ E

theorem allPhases.extract {f : WordTest} (p : allPhases B D n Y K f E)
    (h : K ⊆ words A C) (i : ℕ) {k : ℕ} (hk : k ≤ C) :
    allPhases B D n Y (K.filter (fun u => hist D u i = k)) f E := by
  intro z hz
  let g (t : ZMod (C+1)) (u : Finset ℕ) :=
    cellWeight D (fun j => cellPhase i t j * z j) u * f u
  have step (t : ZMod (C+1)) :
      deltaCost B n Y K (fun u => rotation k t * g t u) ≤ ‖rotation k t‖ * E := by
    rw [deltaCost_smul]
    exact mul_le_mul_of_nonneg_left (p _ fun j => by rw [norm_mul, cellPhase_unit, hz, mul_one])
      (norm_nonneg _)
  rw [deltaCost_filter]
  have e : (∑ t : ZMod (C+1), ‖rotation k t‖ * E) = E := by rw [← sum_mul, rotation_sum, one_mul]
  refine le_trans (le_of_eq (deltaCost_congr B n Y ?_)) ((deltaCost_sum univ K
    (fun t u => rotation k t * g t u) B n Y).trans ((sum_le_sum (fun t _ => step t)).trans e.le))
  intro u hu
  simp only [g, cellWeight_mul, ← mul_assoc, ← sum_mul, hist_orth D i (h hu) hk,
    ite_mul, one_mul, zero_mul]


theorem allPhases.restrict {f : WordTest} (p : allPhases B D n Y K f E)
    (h : K ⊆ words A C) {k : Histogram} (hk : ∀ i, k i ≤ C) (s : Finset ℕ) :
    allPhases B D n Y (K.filter (fun u => ∀ i ∈ s, hist D u i = k i)) f E := by
  induction s using Finset.induction_on with
  | empty => simpa using p
  | @insert i s hi ih =>
    have e := ih.extract ((filter_subset _ _).trans h) i (hk i)
    have eq : K.filter (fun u => ∀ j ∈ insert i s, hist D u j = k j) =
        (K.filter (fun u => ∀ j ∈ s, hist D u j = k j)).filter (fun u => hist D u i = k i) := by
      ext u
      rw [mem_filter, mem_filter, mem_filter]
      simp [and_comm, and_left_comm]
    rw [eq]
    exact e

theorem allPhases.extract_all {f : WordTest} (p : allPhases B D n Y K f E)
    (h : K ⊆ words A C) {k : Histogram} (hk : k ∈ K.image (hist D)) :
    deltaCost B n Y (K.filter (fun u => hist D u = k)) f ≤ E := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
  have a := p.restrict h (k := hist D v) (hist_bounded D (h hv)) (range C)
    (fun _ => 1) (fun _ => norm_one)
  have eq : (K.filter (fun u => hist D u = hist D v)) =
      K.filter (fun u => ∀ j ∈ range C, hist D u j = hist D v j) := by
    refine filter_congr fun u hu => ?_
    refine ⟨fun he j _ => congrFun he j, fun he => ?_⟩
    funext j
    by_cases hj : j < C
    · exact he _ (mem_range.mpr hj)
    rw [hist_cut D (h hu) (le_of_not_gt hj), hist_cut D (h hv) (le_of_not_gt hj)]
  rw [eq]
  simpa only [cellWeight_one, one_mul] using a

theorem extract_bound (ω : Weight N) (hn : 0 < n) (ha : 1 ≤ A)
    (hs : K ⊆ words A C) (hb : ∀ u ∈ K, product u ≤ B)
    (p : allPhases B D n Y K (wordCoeff ω A C) E) :
    pairNorm ω D n A Y C K ≤ ((K.image (hist D)).card : ℝ) * E := by
  rw [pair_cost_eq ω D Y hn ha hs hb, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ E (fun _ hk => p.extract_all hs hk)

end

end Paper
end PierceResidues
