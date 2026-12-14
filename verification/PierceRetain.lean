module

public import PierceAtoms

/-!
# Local omissions in the two experiments

Control the discarded mass by subtraction for the two unweighted
experiments. The output record keeps its final numerator. No count or
factor test used for a given comparison has to be imposed at a later one.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset
open scoped Classical

noncomputable section

variable {A Y C X D N n m : ℕ} {u : Finset ℕ} {B E δ η : ℝ}

def atomMass (C : ℕ) (c : Cell) : ℝ :=
  (C:ℝ) / c.den * ∑ z ∈ sample c.den C, value c.den c z

theorem value_nonneg (n : ℕ) (c : Cell) (z : ℤ) : 0 ≤ value n c z := by
  unfold value
  split <;> positivity

theorem atomMass_nonneg (C : ℕ) (c : Cell) : 0 ≤ atomMass C c :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => value_nonneg _ _ _)

theorem atom_unit (C : ℕ) (r : Record) (c : Cell) :
    atom C r c (fun _ => 1) = (atomMass C c : ℂ) := by
  simp [atom, atomMass]

theorem atom_bound (C : ℕ) (c : Cell) (r : Record) (F : StateTest)
    (hf : ∀ s, ‖F s‖ ≤ B) : ‖atom C r c F‖ ≤ atomMass C c * B := by
  rw [atom, atomMass, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast,
    mul_assoc, sum_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum ?_)) (by positivity)
  intro i _
  rw [norm_mul, Complex.norm_of_nonneg (value_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_left (hf _) (value_nonneg _ _ _)

theorem atomMass_estimate (hn : 0 < n) (hc : 0 < C)
    {c : Cell} (h : Admissible n u c) :
    |atomMass C c - 1| ≤ (C:ℝ) * product u / n := by
  have ha : 0 < c.den := h.1.symm ▸ after_pos hn u
  have hm := h.2.1
  let t := (sample c.den C).filter fun z => z ≡ (c.den:ℤ) * c.phase [ZMOD (c.modulus:ℤ)]
  have b : |(t.card : ℝ) - (c.den:ℝ) / (C * (c.modulus:ℝ))| ≤ 1 :=
    progression ha hc hm ((c.den:ℤ) * c.phase)
  have e : (∑ z ∈ sample c.den C, value c.den c z) = (t.card:ℝ) * (c.modulus : ℝ) := by
    unfold t
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    rfl
  have e' : atomMass C c - 1 = (C:ℝ) / c.den * c.modulus *
      ((t.card:ℝ) - c.den / ((C:ℝ) * c.modulus)) := by
    rw [atomMass, e]
    field_simp
  rw [e', abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (C:ℝ) / c.den * c.modulus)]
  refine (mul_le_of_le_one_right (by positivity) b).trans ?_
  rw [h.1, ← residue_ratio hn]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.2.2.2 :
    (c.modulus:ℝ) ≤ (residue n u).modulus) (by positivity)

abbrev Cells := Finset ℕ → Cell

def experiment (ω : Weight N) (D n A C : ℕ) (g : Cells) (F : StateTest) : ℂ :=
  realLaw A C (fun u => ω (product u) * atom C (record n D u) (g u) F)

def total (A C : ℕ) (g : Cells) :=
  ∑ u ∈ words A C, mass A C u * atomMass C (g u)

theorem total_nonneg (A C : ℕ) (g : Cells) : 0 ≤ total A C g :=
  sum_nonneg fun _ _ => mul_nonneg (mass_nonneg _ _ _) (atomMass_nonneg _ _)

theorem total_eq (N D n A C : ℕ) (g : Cells) :
    ‖experiment (trivialWeight N) D n A C g (fun _ => 1)‖ = total A C g := by
  have b : experiment (trivialWeight N) D n A C g (fun _ => 1) = (total A C g : ℂ) := by
    simp only [experiment, realLaw, atom_unit, total, Complex.ofReal_sum, Complex.ofReal_mul,
      trivialWeight, one_mul]
  rw [b, Complex.norm_of_nonneg (total_nonneg _ _ _)]

theorem total_run (hn : 0 < n) (hA : 1 ≤ A) (hc : A ≤ C) :
    total A C (residue n) ≤ 1 := by
  rw [← total_eq n 2 n, experiment]
  have e := run_atoms (trivialWeight n) hn hA hc 2 (fun _ => 1)
  unfold wordAtom at e
  rw [← e]
  exact runGrid_bound _ hn hA hc zero_le_one (fun _ _ => norm_one.le) _

theorem total_fresh (hn : 0 < n) (hA : 1 ≤ A) (hy : A ≤ Y) (hc : Y ≤ C) :
    total A C (second n Y) ≤ 1 := by
  rw [← total_eq n 2 n, experiment, ← fresh_atoms (trivialWeight n) hn hA hy hc]
  refine realLaw_bound_single hA hy fun u _ => ?_
  simp only [trivialWeight, one_mul]
  exact runGrid_bound _ (after_pos hn u) (hA.trans hy) hc zero_le_one (fun _ _ => norm_one.le) _

def partialExperiment (ω : Weight N) (D n A C : ℕ) (g : Cells) (K : Finset (Finset ℕ))
    (F : StateTest) : ℂ :=
  ∑ u ∈ K, (mass A C u : ℂ) * (ω (product u) * atom C (record n D u) (g u) F)

structure Retain (A C n : ℕ) (K : Finset (Finset ℕ)) (δ η : ℝ) : Prop where
  sub : K ⊆ words A C
  loss : (∑ u ∈ words A C \ K, mass A C u) ≤ δ
  approx : ∀ u ∈ K, (C:ℝ) * product u / n ≤ η

variable {K : Finset (Finset ℕ)} {g : Cells}

theorem Retain.mass (h : Retain A C n K δ η) (ha : 1 ≤ A) (hc : A ≤ C) :
    (∑ u ∈ K, Paper.mass A C u) ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg h.sub (fun _ _ _ => mass_nonneg _ _ _)).trans
    (mass_sum ha hc).le

theorem Retain.omitted (h : Retain A C n K δ η) (hn : 0 < n) (ha : 1 ≤ A) (hc : A ≤ C)
    (he : 0 ≤ η) (hg : ∀ u ∈ K, Admissible n u (g u)) (ht : total A C g ≤ 1) :
    (∑ u ∈ words A C \ K, Paper.mass A C u * atomMass C (g u)) ≤ δ + η := by
  have good : (∑ u ∈ K, Paper.mass A C u) - (∑ u ∈ K, Paper.mass A C u * atomMass C (g u)) ≤ η := by
    rw [← sum_sub_distrib]
    refine le_trans ?_ (mul_le_of_le_one_right he (h.mass ha hc))
    rw [mul_sum]
    refine sum_le_sum fun u hu => ?_
    have b := (abs_sub_le_iff.mp ((atomMass_estimate hn (ha.trans hc) (hg u hu)).trans
      (h.approx u hu))).2
    nlinarith [mul_le_mul_of_nonneg_left b (mass_nonneg A C u)]
  unfold total at ht
  rw [← sum_sdiff h.sub] at ht
  have hm := mass_sum ha hc
  rw [← sum_sdiff h.sub] at hm
  linarith [h.loss]

theorem Retain.drop (h : Retain A C n K δ η) (hn : 0 < n) (ha : 1 ≤ A) (hc : A ≤ C)
    (he : 0 ≤ η) (hg : ∀ u ∈ K, Admissible n u (g u)) (ht : total A C g ≤ 1)
    (ω : Weight N) (D : ℕ) (hB : 0 ≤ B) (F : StateTest) (hf : ∀ s, ‖F s‖ ≤ B) :
    ‖experiment ω D n A C g F - partialExperiment ω D n A C g K F‖ ≤ (δ+η) * B := by
  rw [experiment, realLaw, ← sum_sdiff h.sub, partialExperiment, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (h.omitted hn ha hc he hg ht) hB))
  rw [sum_mul]
  refine sum_le_sum fun u hu => ?_
  rw [norm_mul, Complex.norm_of_nonneg (mass_nonneg _ _ _), norm_mul,
    ω.unit _ (product_pos (words_sub ha (mem_sdiff.mp hu).1)), one_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (atom_bound _ _ _ _ hf) (mass_nonneg _ _ _)


def restrictedPair (N D n A Y C : ℕ) (K : Finset (Finset ℕ)) (E : ℝ) : Prop :=
  ∀ (ω : Weight N) (F : StateTest) (B : ℝ), 0 ≤ B → (∀ s, ‖F s‖ ≤ B) →
    ‖partialExperiment ω D n A C (residue n) K F -
      partialExperiment ω D n A C (second n Y) K F‖ ≤ B * E

theorem Retain.pair (h : Retain A C n K δ η) (hn : 0 < n) (ha : 1 ≤ A)
    (hy : A ≤ Y) (hc : Y ≤ C) (he : 0 ≤ η) (q : restrictedPair N D n A Y C K E) :
    pairBound N D n A Y C (E + 2 * (δ + η)) := by
  intro ω F B hb hf
  have a := h.drop hn ha (hy.trans hc) he
    (fun u hu => residue_admissible hn (product_pos (words_sub ha (h.sub hu))))
    (total_run hn ha (hy.trans hc)) ω D hb F hf
  have b := h.drop hn ha (hy.trans hc) he
    (fun u hu => second_admissible hn (product_pos (words_sub ha (h.sub hu))) Y)
    (total_fresh hn ha hy hc) ω D hb F hf
  have c := q ω F B hb hf
  rw [run_atoms ω hn ha (hy.trans hc), fresh_atoms ω hn ha hy hc]
  change ‖experiment ω D n A C (residue n) F - experiment ω D n A C (second n Y) F‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (partialExperiment ω D n A C (residue n) K F) _).trans ?_
  refine le_trans (add_le_add a (norm_sub_le_norm_sub_add_norm_sub _
    (partialExperiment ω D n A C (second n Y) K F) _)) ?_
  rw [norm_sub_rev] at b
  linarith

theorem atom_constant (F : Record → ℂ) (c : Cell) (C : ℕ) (r : Record) :
    atom C r c (fun s => F s.record) = (atomMass C c : ℂ) * F r := by
  simp only [atom, atomMass, State.record, Prod.mk.eta, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_sum, ← sum_mul, mul_assoc]

theorem Retain.last (h : Retain A C n K δ η) (hn : 0 < n) (ha : 1 ≤ A)
    (hc : A ≤ C) (he : 0 ≤ η) (N D : ℕ) :
    lastBound N D n A C (2 * (δ + η)) := by
  intro ω f B hB hf
  have hsub (u : Finset ℕ) (hu : u ∈ K) := residue_admissible hn
    (product_pos (words_sub ha (h.sub hu)))
  have a := h.drop hn ha hc he hsub (total_run hn ha hc) ω D hB
    (fun s => f s.record) (fun s => hf _)
  let v (u : Finset ℕ) := (Paper.mass A C u : ℂ) * weighted ω n D f u
  have b : ‖∑ u ∈ words A C \ K, v u‖ ≤ δ * B := by
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h.loss hB))
    rw [sum_mul]
    refine sum_le_sum fun u hu => ?_
    rw [show v u = _ by rfl, norm_mul, Complex.norm_of_nonneg (mass_nonneg _ _ _),
      weighted, norm_mul, ω.unit _ (product_pos (words_sub ha (mem_sdiff.mp hu).1)), one_mul]
    exact mul_le_mul_of_nonneg_left (hf _) (mass_nonneg _ _ _)
  have e : ‖partialExperiment ω D n A C (residue n) K (fun s => f s.record) -
      ∑ u ∈ K, v u‖ ≤ η * B := by
    rw [partialExperiment, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_of_le_one_left (mul_nonneg he hB)
      (h.mass ha hc)))
    rw [sum_mul]
    refine sum_le_sum fun u hu => ?_
    unfold v weighted
    rw [atom_constant, ← mul_sub, ← mul_sub, ← sub_one_mul, norm_mul,
      Complex.norm_of_nonneg (mass_nonneg _ _ _), norm_mul, ω.unit _ (product_pos
        (words_sub ha (h.sub hu))), one_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      ((atomMass_estimate hn (ha.trans hc) (hsub u hu)).trans (h.approx u hu))
      (hf _) (norm_nonneg _) he) (mass_nonneg _ _ _)
  rw [run_atoms ω hn ha hc]
  change ‖experiment ω D n A C (residue n) _ - ∑ u ∈ words A C, v u‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (partialExperiment ω D n A C (residue n) K (fun s => f s.record)) _).trans ?_
  refine le_trans (add_le_add a (norm_sub_le_norm_sub_add_norm_sub _ (∑ u ∈ K, v u) _)) ?_
  rw [← sum_sdiff h.sub, norm_sub_rev (∑ u ∈ K, v u) (_ + _), add_sub_cancel_right]
  linarith

end

end Paper
end PierceResidues
