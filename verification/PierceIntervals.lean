module

public import PierceWeights

/-!
# Splitting the expansion at an integer cutoff

The exact identities use physical remainders. Across a junction the
denominator may be divided by the gcd supplied by the preceding digits.
A positive common rescaling preserves the digit set and strict openness.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset

noncomputable section

variable {A Y C X N M n m : ℕ} {u v : Finset ℕ}

theorem adjacent_disjoint (hu : u ∈ words A Y) (hv : v ∈ words Y C) : Disjoint u v :=
  disjoint_left.mpr fun _ ha hb =>
    (mem_Ico.mp (mem_words.mp hu ha)).2.not_ge (mem_Ico.mp (mem_words.mp hv hb)).1

theorem adjacent_union (hA : A ≤ Y) (hY : Y ≤ C) (hu : u ∈ words A Y) (hv : v ∈ words Y C) : u ∪ v ∈ words A C := by
  rw [mem_words]
  intro a h
  rcases mem_union.mp h with h | h
  · obtain ⟨l,r⟩ := mem_Ico.mp (mem_words.mp hu h)
    exact mem_Ico.mpr ⟨l, r.trans_le hY⟩
  · obtain ⟨l,r⟩ := mem_Ico.mp (mem_words.mp hv h)
    exact mem_Ico.mpr ⟨by omega, r⟩

theorem hist_union (hd : Disjoint u v) (D : ℕ) :
    hist D (u ∪ v) = hist D u + hist D v := by
  funext i
  rw [hist, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
  rfl

theorem product_union (hd : Disjoint u v) :
    product (u ∪ v) = product u * product v := prod_union hd

theorem split_sum {R : Type*} [AddCommMonoid R] (ha : A ≤ Y) (hy : Y ≤ C)
    (f : Finset ℕ → R) :
    ∑ w ∈ words A C, f w = ∑ u ∈ words A Y, ∑ v ∈ words Y C, f (u ∪ v) := by
  rw [← sum_product']
  symm
  refine sum_bij' (fun t _ => t.1 ∪ t.2) (fun w _ => (w ∩ Ico A Y, w ∩ Ico Y C))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    obtain ⟨h, k⟩ := mem_product.mp ht
    rw [mem_words, ← Ico_union_Ico_eq_Ico ha hy]
    exact union_subset_union (mem_words.mp h) (mem_words.mp k)
  · intro w _
    exact mem_product.mpr ⟨mem_words.mpr inter_subset_right, mem_words.mpr inter_subset_right⟩
  · rintro ⟨s,t⟩ h
    obtain ⟨hs, ht⟩ := mem_product.mp h
    have ds : Disjoint s (Ico Y C) := adjacent_disjoint hs (mem_words.mpr subset_rfl)
    have dt : Disjoint (Ico A Y) t := adjacent_disjoint (mem_words.mpr subset_rfl) ht
    simp only [union_inter_distrib_right, inter_eq_left.mpr (mem_words.mp hs),
      inter_eq_left.mpr (mem_words.mp ht), disjoint_iff_inter_eq_empty.mp ds,
      disjoint_iff_inter_eq_empty.mp dt.symm, empty_union, union_empty]
  · intro w hw
    rw [← inter_union_distrib_left, Ico_union_Ico_eq_Ico ha hy, inter_eq_left.mpr (mem_words.mp hw)]

def realLaw (A X : ℕ) (f : WordTest) : ℂ :=
  ∑ u ∈ words A X, (mass A X u : ℂ) * f u

theorem realLaw_split (ha : 1 ≤ A) (hy : A ≤ Y) (hc : Y ≤ C) (f : WordTest) :
    realLaw A C f = realLaw A Y (fun u => realLaw Y C fun v => f (u ∪ v)) := by
  unfold realLaw
  rw [split_sum hy hc]
  refine sum_congr rfl fun u hu => ?_
  rw [mul_sum]
  exact sum_congr rfl fun v hv => by rw [mass_mul ha hy hu hv, Complex.ofReal_mul, mul_assoc]

theorem realLaw_bound (ha : 1 ≤ A) (hx : A ≤ X) {f g : WordTest} {B : ℝ}
    (h : ∀ u ∈ words A X, ‖f u - g u‖ ≤ B) :
    ‖realLaw A X f - realLaw A X g‖ ≤ B := by
  rw [realLaw, realLaw, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_) (model_const ha hx B).le)
  intro u hu
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mass_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_left (h u hu) (mass_nonneg _ _ _)

theorem open_cut_mem (hA : A ≤ X) (h : A*m ≤ N) : digits N X m ∈ words A X := by
  exact mem_words.mpr fun _ ha => valid_mem (cut_spec hA h).1 (List.mem_toFinset.mp ha)

theorem cut_append (N m : ℕ) (h : C ≤ X) :
    cut N X m = ((cut N C m).1 ++ (cut N X (cut N C m).2).1, (cut N X (cut N C m).2).2) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [cut]
    | succ m =>
      by_cases hc : N / (m+1) < C
      · rw [cut, cut, ite_eq_left hc, ite_eq_left (hc.trans_le h)]
        simp only [List.cons_append]
        rw [ih _ (Nat.mod_lt N (Nat.succ_pos m))]
      · have e : cut N C (m+1) = ([], m+1) := by rw [cut, ite_eq_right hc]
        rw [e]
        simp

theorem digits_append (N m : ℕ) (h : C ≤ X) :
    digits N X m = digits N C m ∪ digits N X (cut N C m).2 := by
  unfold digits
  rw [cut_append N m h, List.toFinset_append]

theorem interior_append (N m : ℕ) (h : C ≤ X) :
    interior N X m ↔ interior N X (cut N C m).2 := by
  unfold interior
  rw [cut_append N m h]

theorem cut_zero (N X : ℕ) : cut N X 0 = ([],0) := by rw [cut]

theorem interior_start (h : A ≤ X) (hn : A*m ≤ N) (hi : interior N X m) :
    0 < m ∧ A*m < N := by
  have hm : 0 < m := by
    by_contra! e
    have h0 : m = 0 := by omega
    have := hi.1
    rw [h0, cut_zero] at this
    exact absurd this (by simp)
  refine ⟨hm, hn.lt_of_ne ?_⟩
  intro eq
  subst N
  have d : A*m/m = A := Nat.mul_div_cancel _ hm
  have z : A*m % m = 0 := Nat.mul_mod_left _ _
  cases m with
  | zero => omega
  | succ m =>
    change A*(m+1)/(m+1) = A at d
    change A*(m+1) % (m+1) = 0 at z
    unfold interior at hi
    rw [cut, d] at hi
    split at hi
    next => simp [z, cut_zero] at hi
    next => have := hi.2; simp only at this; nlinarith

theorem interior_prior (hA : A ≤ C) (h : C ≤ X) (hn : A*m ≤ N)
    (hi : interior N X m) : interior N C m :=
  interior_start h (cut_spec hA hn).2.2.1 ((interior_append N m h).mp hi)

theorem interior_scale {b : ℕ} (hb : 0 < b) (N X m : ℕ) :
    interior (b*N) X (b*m) ↔ interior N X m := by
  rw [interior, cut_scale hb]
  change 0 < b * _ ∧ X * (b * _) < b * N ↔ _
  rw [mul_left_comm X b, Nat.mul_lt_mul_left hb, Nat.mul_pos_iff_of_pos_left hb]
  rfl


def gain (n : ℕ) (u : Finset ℕ) := Nat.gcd n (product u)

def after (n : ℕ) (u : Finset ℕ) := denominator n (product u)

def output (n X m : ℕ) := (cut n X m).2 / gain n (digits n X m)

theorem gain_pos (hn : 0 < n) (u : Finset ℕ) : 0 < gain n u := Nat.gcd_pos_of_pos_left _ hn

theorem after_pos (hn : 0 < n) (u : Finset ℕ) : 0 < after n u := den_pos hn _

theorem gain_dvd (n : ℕ) (u : Finset ℕ) : gain n u ∣ n := Nat.gcd_dvd_left _ _

theorem after_dvd (n : ℕ) (u : Finset ℕ) : after n u ∣ n := Nat.div_dvd_of_dvd (gain_dvd n u)

theorem gain_mul_after (n : ℕ) (u : Finset ℕ) : gain n u * after n u = n :=
  Nat.mul_div_cancel' (gain_dvd n u)

theorem gain_join (hn : 0 < n) (hd : Disjoint u v) :
    gain n (u ∪ v) = gain n u * gain (after n u) v := by
  rw [gain, product_union hd, split_gcd hn]
  rfl

theorem after_join (hn : 0 < n) (hd : Disjoint u v) :
    after n (u ∪ v) = after (after n u) v := by
  rw [after, product_union hd, den_mul hn]
  rfl

theorem product_grid (hA : 1 ≤ A) (hC : A ≤ C) (hm : A*m ≤ n) :
    product (digits n C m) = (cut n C m).1.prod :=
  product_digits (hA.trans hC) ((Nat.le_mul_of_pos_left _ hA).trans hm)

theorem gain_dvd_remainder (hC : 1 ≤ C) (hm : m ≤ n) :
    gain n (digits n C m) ∣ (cut n C m).2 := by
  have h := (cut_grid hC hm).2.1.value
  rw [scaled_formula, ← product_digits hC hm] at h
  exact Int.natCast_dvd_natCast.mp (Dvd.intro _ h)

theorem gain_mul_output (hC : 1 ≤ C) (hm : m ≤ n) :
    gain n (digits n C m) * output n C m = (cut n C m).2 :=
  Nat.mul_div_cancel' (gain_dvd_remainder hC hm)

theorem output_open (hC : 1 ≤ C) (hm : m ≤ n) (hn : 0 < n) :
    interior n C m ↔ 0 < output n C m ∧ C * output n C m < after n (digits n C m) := by
  have h := gain_pos hn (digits n C m)
  rw [← Nat.mul_lt_mul_left h, mul_zero, ← Nat.mul_lt_mul_left h (b := C*output n C m),
    mul_left_comm _ C, gain_mul_after, gain_mul_output hC hm]
  rfl

theorem tail_digits (hC : 1 ≤ C) (hn : 0 < n) (hm : m ≤ n) (X : ℕ) :
    digits n X (cut n C m).2 =
      digits (after n (digits n C m)) X (output n C m) := by
  have h := digits_scale (gain_pos hn (digits n C m)) (after n (digits n C m)) X (output n C m)
  rw [gain_mul_after, gain_mul_output hC hm] at h
  exact h

theorem tail_interior (hC : 1 ≤ C) (hn : 0 < n) (hm : m ≤ n) (h : C ≤ X) :
    interior n X m ↔ interior (after n (digits n C m)) X (output n C m) := by
  have e := interior_scale (gain_pos hn (digits n C m)) (after n (digits n C m)) X (output n C m)
  rw [gain_mul_after, gain_mul_output hC hm, ← interior_append n m h] at e
  exact e

theorem tail_join (hC : 1 ≤ C) (hn : 0 < n) (hm : m ≤ n) (h : C ≤ X) :
    digits n X m = digits n C m ∪ digits (after n (digits n C m)) X (output n C m) :=
  (digits_append n m h).trans (by rw [tail_digits hC hn hm])

theorem tail_disjoint (hC : 1 ≤ C) (hn : 0 < n) (hm : m ≤ n) (h : C ≤ X) :
    Disjoint (digits n C m) (digits (after n (digits n C m)) X (output n C m)) := by
  rw [← tail_digits hC hn hm]
  exact adjacent_disjoint (mem_words.mpr (digits_subset hC hm))
    (open_cut_mem h (cut_grid hC hm).2.2.1)

theorem output_tail (hC : 1 ≤ C) (hn : 0 < n) (hm : m ≤ n) (h : C ≤ X) :
    output n X m = output (after n (digits n C m)) X (output n C m) := by
  have e := cut_scale (gain_pos hn (digits n C m)) (after n (digits n C m)) X (output n C m)
  rw [gain_mul_after, gain_mul_output hC hm] at e
  rw [output, tail_join hC hn hm h, gain_join hn (tail_disjoint hC hn hm h),
    cut_append n m h]
  simp only [e, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (gain_pos hn _)]
  rfl

end

end Paper
end PierceResidues
