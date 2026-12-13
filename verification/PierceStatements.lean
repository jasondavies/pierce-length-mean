module

public import PierceShort

/-!
# Precise statements of the two main theorems

The distance is written in dual form, testing against every real function
of absolute value at most one. For finitely supported laws this is exactly
the sum of the absolute differences of atom masses, as proved below.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter

noncomputable section

variable {N D X j : ℕ} {s u : Finset ℕ}

abbrev Histogram := ℕ → ℕ
abbrev Record := Histogram × ℕ

/-- Counts in [D^i,D^(i+1)), with trailing zeros beyond the cutoff. -/
def hist (D : ℕ) (u : Finset ℕ) (i : ℕ) : ℕ :=
  (u.filter fun a => Nat.log D a = i).card

def record (N D : ℕ) (u : Finset ℕ) : Record :=
  (hist D u, Nat.gcd N (product u))

theorem hist_explicit (hD : 2 ≤ D) (hu : u ∈ words 1 X) (i : ℕ) :
    hist D u i = (u.filter fun a => D ^ i ≤ a ∧ a < D ^ (i+1)).card := by
  unfold hist
  congr 1
  refine filter_congr fun a ha => ?_
  have ha' : 1 ≤ a := (mem_Ico.mp (mem_words.mp hu ha)).1
  exact Nat.log_eq_iff (.inr ⟨hD, by omega⟩)

theorem hist_total (hu : u ∈ words 1 X) (D : ℕ) :
    ∑ i ∈ range X, hist D u i = u.card := by
  symm
  refine card_eq_sum_card_fiberwise (f := Nat.log D) ?_
  intro a ha
  exact mem_range.mpr ((Nat.log_le_self D a).trans_lt (mem_Ico.mp (mem_words.mp hu ha)).2)

def avg (s : Finset ℕ) (f : ℕ → ℝ) : ℝ := (∑ m ∈ s, f m) / s.card

def model (A X : ℕ) (f : Finset ℕ → ℝ) : ℝ := ∑ u ∈ words A X, mass A X u * f u

def distanceLE {α : Type*} (mu nu : (α → ℝ) → ℝ) (ε : ℝ) : Prop :=
  ∀ f : α → ℝ, (∀ a, |f a| ≤ 1) → |mu f - nu f| ≤ ε

theorem distanceLE_iff {α : Type*} (t : Finset α) (p q : α → ℝ) (ε : ℝ) :
    distanceLE (fun f => ∑ a ∈ t, p a * f a) (fun f => ∑ a ∈ t, q a * f a) ε ↔
    ∑ a ∈ t, |p a - q a| ≤ ε := by
  constructor
  · intro h
    let f (a : α) : ℝ := if q a ≤ p a then 1 else -1
    have b := le_trans (le_abs_self _) (h f (fun a => by unfold f; split <;> simp))
    rw [← sum_sub_distrib] at b
    refine le_trans (le_of_eq (sum_congr rfl ?_)) b
    intro a _
    unfold f
    split
    next h => simp [abs_of_nonneg (sub_nonneg.mpr h)]
    next h => rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; ring
  · intro h f hf
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans h)
    intro a _
    rw [← sub_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf a)

def gridLaw (N D X : ℕ) (s : Finset ℕ) (f : Record → ℝ) : ℝ :=
  avg s fun m => f (record N D (digits N X m))

def modelLaw (N D X : ℕ) (f : Record → ℝ) : ℝ := model 1 X fun u => f (record N D u)

def jointGrid (N D X : ℕ) (f : ℕ × Record → ℝ) : ℝ :=
  avg (full N) fun m => f (Nat.gcd m N, record N D (digits N X m))

def jointModel (N D X : ℕ) (f : ℕ × Record → ℝ) : ℝ :=
  avg (full N) fun m => model 1 X fun u => f (Nat.gcd m N, record N D u)

def terminated (N X : ℕ) (s : Finset ℕ) : ℝ :=
  avg s fun m => if (cut N X m).2 = 0 then 1 else 0

def cutoffRange (N X : ℕ) : Prop :=
  2 ≤ X ∧ log (X : ℝ) ≤ log (N : ℝ) / (96 * log (log (N : ℝ)))

def comparisonAt (N D X : ℕ) (ε : ℝ) : Prop :=
  (∀ s, Grid N s → distanceLE (gridLaw N D X s) (modelLaw N D X) ε ∧
    terminated N X s ≤ ε) ∧ distanceLE (jointGrid N D X) (jointModel N D X) ε

/-- Theorem 1.2, including the starting gcd, both grids and the termination bound. -/
def Comparison : Prop :=
  ∃ D : ℕ, 2 ≤ D ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ X, cutoffRange N X →
      comparisonAt N D X (C * exp (-c * (log (N : ℝ) / log (X : ℝ))))

/-- Theorem 1.1, including the uniform range of the lower tail on both grids. -/
def Main : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    log (N : ℝ) / (100 * log (log (N : ℝ))) ≤ Q N ∧
    log (N : ℝ) / (100 * log (log (N : ℝ))) ≤ Qcoprime N ∧
    ∀ s, Grid N s → ∀ j : ℕ, 1 ≤ j →
      (j : ℝ) ≤ log (N : ℝ) / (100 * log (log (N : ℝ))) →
      freq N j s ≤ C * exp (-c * (log (N : ℝ) / j))

theorem count_test (hX : 1 ≤ X) (hs : s ⊆ full N) {ε : ℝ}
    (h : distanceLE (gridLaw N D X s) (modelLaw N D X) ε) (j : ℕ) :
    freq N j s ≤ (∑ u ∈ words 1 X with u.card ≤ j, mass 1 X u) + ε := by
  let f (r : Record) : ℝ := if ∑ i ∈ range X, r.1 i ≤ j then 1 else 0
  have key (u : Finset ℕ) (hu : u ∈ words 1 X) :
      f (record N D u) = if u.card ≤ j then (1 : ℝ) else 0 := by
    simp only [f, record, hist_total hu]
  have e := (abs_sub_le_iff.mp (h f (fun r => by unfold f; split <;> simp))).1
  have eq : modelLaw N D X f = ∑ u ∈ words 1 X with u.card ≤ j, mass 1 X u := by
    rw [modelLaw, model, sum_filter]
    refine sum_congr rfl fun u hu => ?_
    rw [key u hu]
    split <;> simp
  rw [eq] at e
  refine le_trans ?_ (sub_le_iff_le_add'.mp e)
  rw [freq, short, ← sum_boole, gridLaw, avg]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro m hm
  have hn := (mem_Icc.mp (hs hm)).2
  rw [key _ (mem_words.mpr (digits_subset hX hn))]
  split
  next h => rw [ite_eq_left ((digits_le_len hX hn).trans h)]
  next => split <;> norm_num

end

end Paper
end PierceResidues
