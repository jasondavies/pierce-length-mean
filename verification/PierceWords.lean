module

public import PierceGrid
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# Words on the actual Pierce grid

We stop at the first zero or before taking the first digit at least X.
The closed interval bound includes both termination and a possible
remainder exactly N/X. No coprimality condition is needed.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset

/-- Length including the division giving zero. -/
def len (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => len N (N % (m + 1)) + 1
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos _)

/-- The actual digits below X, in order, and the first unused numerator. -/
def cut (N X : ℕ) : ℕ → List ℕ × ℕ
  | 0 => ([], 0)
  | m + 1 =>
    if N / (m + 1) < X then
      let next := cut N X (N % (m + 1))
      (N / (m + 1) :: next.1, next.2)
    else ([], m + 1)
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos _)

def digits (N X m : ℕ) : Finset ℕ := (cut N X m).1.toFinset

def full (N : ℕ) := Icc 1 N

def reduced (N : ℕ) := (full N).filter (Nat.Coprime N)

noncomputable def meanOn (N : ℕ) (s : Finset ℕ) : ℝ :=
  (∑ m ∈ s, (len N m : ℝ)) / s.card

noncomputable def Q (N : ℕ) : ℝ := (∑ m ∈ full N, (len N m : ℝ)) / N

noncomputable def Qcoprime (N : ℕ) : ℝ := meanOn N (reduced N)

variable {N X m A : ℕ} {u : List ℕ}

theorem full_card (N : ℕ) : (full N).card = N := by simp [full]

theorem Q_eq (N : ℕ) : Q N = meanOn N (full N) := by
  rw [Q, meanOn, full_card]

theorem len_pos (N : ℕ) (hm : 0 < m) : 0 < len N m := by
  cases m with
  | zero => omega
  | succ => rw [len]; omega

theorem valid_mem (hu : Valid A X u) {a : ℕ} (ha : a ∈ u) : a ∈ Ico A X := by
  induction u generalizing A a with
  | nil => simp at ha
  | cons b v ih =>
    rw [Valid] at hu
    rcases List.mem_cons.mp ha with rfl | h
    · have sub : ∀ {w : List ℕ} {B : ℕ}, Valid B X w → B ≤ X := by
        intro w
        induction w with
        | nil => exact fun h => h
        | cons a w ih' =>
          intro B h
          rw [Valid] at h
          exact h.1.trans ((Nat.le_succ _).trans (ih' h.2))
      exact mem_Ico.mpr ⟨hu.1, sub hu.2⟩
    · obtain ⟨hb, hx⟩ := mem_Ico.mp (ih hu.2 h)
      exact mem_Ico.mpr ⟨by omega, hx⟩

theorem valid_sorted (hu : Valid A X u) : u.SortedLT := by
  induction u generalizing A with
  | nil => exact List.sortedLT_iff_pairwise.mpr .nil
  | cons a v ih =>
    rw [Valid] at hu
    exact List.sortedLT_iff_pairwise.mpr (List.pairwise_cons.mpr
      ⟨fun b hb => (mem_Ico.mp (valid_mem hu.2 hb)).1,
       List.sortedLT_iff_pairwise.mp (ih hu.2)⟩)

theorem next_smaller (N : ℕ) (hm : 0 < m) :
    (N / m + 1) * (N % m) ≤ N := by
  rw [add_mul, one_mul]
  calc
    _ ≤ N / m * m + N % m :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mod_lt N hm).le) _
    _ = N := by rw [mul_comm, Nat.div_add_mod]

theorem cut_spec (hA : A ≤ X) (hm : A * m ≤ N) :
    Valid A X (cut N X m).1 ∧ Trace N m (cut N X m).1 (cut N X m).2 ∧
    X * (cut N X m).2 ≤ N ∧ (cut N X m).1.length + len N (cut N X m).2 = len N m := by
  induction m using Nat.strong_induction_on generalizing A with
  | h m ih =>
    cases m with
    | zero => simp [cut, Trace, Valid, hA]
    | succ m =>
      rw [cut]
      split
      next h =>
        obtain ⟨v, tr, small, eq⟩ :=
          ih _ (Nat.mod_lt N (Nat.succ_pos m)) h (next_smaller N (Nat.succ_pos m))
        refine ⟨⟨(Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr hm, v⟩,
          ⟨Nat.succ_pos _, rfl, tr⟩, small, ?_⟩
        simp only [List.length_cons]
        rw [show len N (m+1) = len N (N % (m+1)) + 1 from by rw [len]]
        omega
      next h =>
        exact ⟨hA, rfl, (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mp (Nat.le_of_not_gt h),
          Nat.zero_add _⟩

theorem cut_grid (hX : 1 ≤ X) (hm : m ≤ N) :
    Valid 1 X (cut N X m).1 ∧ Trace N m (cut N X m).1 (cut N X m).2 ∧
    X * (cut N X m).2 ≤ N ∧ (cut N X m).1.length + len N (cut N X m).2 = len N m :=
  cut_spec hX (by simpa)

theorem digits_subset (hX : 1 ≤ X) (hm : m ≤ N) : digits N X m ⊆ Ico 1 X := by
  intro a ha
  exact valid_mem (cut_grid hX hm).1 (List.mem_toFinset.mp ha)

theorem digits_card (hX : 1 ≤ X) (hm : m ≤ N) :
    (digits N X m).card + len N (cut N X m).2 = len N m := by
  unfold digits
  rw [List.toFinset_card_of_nodup (valid_sorted (cut_grid hX hm).1).nodup]
  exact (cut_grid hX hm).2.2.2

theorem digits_le_len (hX : 1 ≤ X) (hm : m ≤ N) : (digits N X m).card ≤ len N m :=
  (Nat.le_add_right _ _).trans (digits_card hX hm).le

theorem last_below (hX : 1 ≤ X) (hm : m ≤ N) :
    (cut N X m).2 = 0 ↔ (digits N X m).card = len N m := by
  have h := digits_card hX hm
  constructor
  · intro e
    simpa [e, len] using h
  · intro he
    by_contra hne
    have := len_pos N (Nat.pos_of_ne_zero hne)
    omega


def product (s : Finset ℕ) : ℕ := ∏ a ∈ s, a

theorem product_pos {s : Finset ℕ} (hs : s ⊆ Ico 1 X) : 0 < product s :=
  prod_pos fun _ h => (mem_Ico.mp (hs h)).1

theorem product_le {s : Finset ℕ} (hs : s ⊆ Ico 1 X) : product s ≤ X ^ s.card := by
  simpa [product] using prod_le_prod (s := s) (f := id) (g := fun _ => X)
    (fun a h => (mem_Ico.mp (hs h)).2.le)

theorem product_digits (hX : 1 ≤ X) (hm : m ≤ N) :
    product (digits N X m) = (cut N X m).1.prod := by
  unfold product digits
  rw [List.prod_toFinset _ (valid_sorted (cut_grid hX hm).1).nodup]
  simp

theorem same_word (hX : 1 ≤ X) {n : ℕ} (hm : m ≤ N) (hn : n ≤ N)
    (he : digits N X m = digits N X n) :
    (cut N X m).1 = (cut N X n).1 := by
  apply (valid_sorted (cut_grid hX hm).1).eq_of_mem_iff (valid_sorted (cut_grid hX hn).1)
  intro a
  rw [← List.mem_toFinset, ← List.mem_toFinset (l := (cut N X n).1)]
  exact Finset.ext_iff.mp he a

/-- Diameter of a closed word cylinder on the grid, with denominators cleared. -/
theorem diameter (hX : 1 ≤ X) {n : ℕ} (hmn : m ≤ n) (hn : n ≤ N)
    (he : digits N X m = digits N X n) :
    X * product (digits N X m) * (n - m) ≤ N := by
  have hm := hmn.trans hn
  obtain ⟨_, tm, em, _⟩ := cut_grid hX hm
  obtain ⟨_, tn, en, _⟩ := cut_grid hX hn
  have p := tm.value
  have q := tn.value
  rw [← same_word hX hm hn he] at q
  rw [affine_formula] at p q
  let v := (cut N X m).1
  have eq : ((cut N X n).2 : ℤ) - (cut N X m).2 =
      (-1 : ℤ)^v.length * v.prod * ((n - m : ℕ) : ℤ) := by
    rw [Nat.cast_sub hmn, mul_sub]
    unfold v
    linear_combination p - q
  have d := congrArg Int.natAbs eq
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
    one_pow, one_mul, Int.natAbs_natCast] at d
  rw [product_digits hX hm, mul_assoc, ← d]
  have md : ((↑(cut N X n).2 : ℤ) - (cut N X m).2).natAbs ≤
      max (cut N X m).2 (cut N X n).2 := by omega
  exact (Nat.mul_le_mul_left X md).trans (by
    rcases max_choice (cut N X m).2 (cut N X n).2 with h | h
    · rw [h]; exact em
    · rw [h]; exact en)

theorem cylinder_bound {s : Finset ℕ} (hX : 1 ≤ X) (hs : s ⊆ full N)
    {w : Finset ℕ} (hw : ∀ m ∈ s, digits N X m = w) :
    (s.card : ℝ) ≤ (N : ℝ) / (X * (product w : ℝ)) + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp only [card_empty, Nat.cast_zero]
    positivity
  let a := s.min' h
  let b := s.max' h
  have ha := s.min'_mem h
  have hb := s.max'_mem h
  have a_le_b : a ≤ b := s.min'_le _ hb
  have sub : s ⊆ Icc a b := fun i hi => mem_Icc.mpr ⟨s.min'_le i hi, s.le_max' i hi⟩
  have nb : b ≤ N := (mem_Icc.mp (hs hb)).2
  have d := diameter hX a_le_b nb ((hw a ha).trans (hw b hb).symm)
  rw [hw a ha, mul_comm] at d
  have hp : 0 < product w := by
    rw [← hw a ha]
    exact product_pos (digits_subset hX (a_le_b.trans nb))
  have hq : ((b - a : ℕ) : ℝ) ≤ (N : ℝ) / (X * (product w : ℝ)) :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast d)
  have size : s.card ≤ b - a + 1 := by
    have := card_le_card sub
    rw [Nat.card_Icc] at this
    omega
  exact le_trans (by exact_mod_cast size : (s.card : ℝ) ≤ ((b - a : ℕ) : ℝ) + 1)
    (add_le_add_left hq _)

end Paper
end PierceResidues
