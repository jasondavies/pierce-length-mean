module

public import PierceDigits

/-!
The final passage from the residue second moment to absolute errors
on an open grid, followed by the contraction argument for comparisons
with retained state. The size and mass bounds are explicit hypotheses.
-/

@[expose] public section

namespace PierceResidues

open Finset

noncomputable section

variable {n C : ℕ} {ι : Type*}

theorem sample_card (hn : 0 < n) (hC : 0 < C) :
    (#(sample n C) : ℝ) * C ≤ n := by
  have hd : (0 : ℤ) < C := by omega
  have he : 0 ≤ ((n : ℤ)-1)/C := Int.ediv_nonneg (by omega) hd.le
  have hi := (Int.le_ediv_iff_mul_le hd).mp
    (show ((n : ℤ)-1) / C ≤ ((n : ℤ)-1)/C from le_rfl)
  have h : (#(sample n C) : ℤ) * C ≤ n := by
    rw [sample, Int.card_Ioc, sub_zero, Int.toNat_of_nonneg he]
    exact hi.trans (by omega)
  exact_mod_cast h

theorem sample_cauchy (hn : 0 < n) (hC : 0 < C) (F : ℤ → ℝ) :
    ((C : ℝ) / n * ∑ k ∈ sample n C, |F k|)^2 ≤
    (C : ℝ) / n * ∑ k ∈ sample n C, F k^2 := by
  have cs := sum_mul_sq_le_sq_mul_sq (sample n C) (fun _ => (1 : ℝ)) (fun k => |F k|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at cs
  have hb : (C : ℝ)/n * #(sample n C) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul, mul_comm]
    exact sample_card hn hC
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left cs (sq_nonneg _)).trans ?_
  rw [sq, mul_assoc, ← mul_assoc _ (#(sample n C) : ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (sum_nonneg fun k _ => sq_nonneg _) hb) (by positivity)

/-- The L1 estimate following (6.7). No sign condition on the coefficients
and no count factor in the error. -/
theorem sample_abs (hn : 0 < n) (hC : 0 < C) (s : Finset ι)
    (f : ι → Cell) (c : ι → ℝ) (hf : ∀ i ∈ s, 0 < (f i).modulus)
    (hc : ∀ i ∈ s, Nat.Coprime n (f i).modulus)
    {M : ℝ} (hm : 0 ≤ M) (hM : ∀ i ∈ s, ((f i).modulus : ℝ) ≤ M) :
    (C : ℝ)/n * ∑ k ∈ sample n C, |∑ i ∈ s, c i * value n (f i) k| ≤
      √(energy s f c) + √((C : ℝ)/n) * M * ∑ i ∈ s, |c i| := by
  let F (k : ℤ) := ∑ i ∈ s, c i * value n (f i) k
  have hs := (abs_sub_le_iff.mp (sampling hn hC s f c hf hc)).1
  have hw : ∑ i ∈ s, |c i| * (f i).modulus ≤ M * ∑ i ∈ s, |c i| := by
    rw [mul_sum]
    refine sum_le_sum (fun i hi => ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _ hi) (abs_nonneg _)
  have hb : ∑ k ∈ sample n C, F k ^ 2 ≤
      (n : ℝ)/C * energy s f c + (M * ∑ i ∈ s, |c i|)^2 := by
    rw [add_comm]
    exact sub_le_iff_le_add.mp (hs.trans (pow_le_pow_left₀ (by positivity) hw 2))
  have hd : (0 : ℝ) ≤ C / (n : ℝ) := by positivity
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  refine (sample_cauchy hn hC F).trans ((mul_le_mul_of_nonneg_left hb hd).trans ?_)
  rw [mul_add, ← mul_assoc, show (C : ℝ)/n * (n/C) = 1 by field_simp, one_mul,
    add_sq, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd]
  have he : energy s f c ≤ √(energy s f c) ^ 2 := by
    by_cases hp : 0 ≤ energy s f c
    · exact (Real.sq_sqrt hp).ge
    exact (le_of_not_ge hp).trans (sq_nonneg _)
  linarith [show 0 ≤ 2 * √(energy s f c) *
      (√((C : ℝ)/n) * M * ∑ i ∈ s, |c i|) by positivity]


/-- Varying final denominators and periods, each record having its own
index set. Bound the total error by twice the worst scale times period. -/
theorem sample_records {κ : Type*} (t : Finset κ) (n : κ → ℕ)
    (hn : ∀ u ∈ t, 0 < n u) (hC : 0 < C) (s : κ → Finset ι)
    (f : κ → ι → Cell) (c : κ → ι → ℝ)
    (hf : ∀ u ∈ t, ∀ i ∈ s u, 0 < (f u i).modulus)
    (hc : ∀ u ∈ t, ∀ i ∈ s u, Nat.Coprime (n u) (f u i).modulus)
    (M : κ → ℝ) (hm : ∀ u ∈ t, 0 ≤ M u)
    (hM : ∀ u ∈ t, ∀ i ∈ s u, ((f u i).modulus : ℝ) ≤ M u)
    {b : ℝ} (hb : 0 ≤ b) (hscale : ∀ u ∈ t, √((C : ℝ)/n u) * M u ≤ b)
    (hmass : ∑ u ∈ t, ∑ i ∈ s u, |c u i| ≤ 2) :
    ∑ u ∈ t, ((C : ℝ)/n u *
      ∑ k ∈ sample (n u) C, |∑ i ∈ s u, c u i * value (n u) (f u i) k|) ≤
      (∑ u ∈ t, √(energy (s u) (f u) (c u))) + 2*b := by
  have he := sum_le_sum (s := t) fun u hu =>
    sample_abs (hn u hu) hC (s u) (f u) (c u) (hf u hu) (hc u hu) (hm u hu) (hM u hu)
  rw [sum_add_distrib] at he
  refine he.trans (add_le_add le_rfl ?_)
  rw [mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmass hb)
  rw [mul_sum]
  exact sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (hscale u hu)
    (sum_nonneg fun i _ => abs_nonneg _)


/-! For these finite probability estimates a law can have missing mass. -/

namespace Transfer

variable {α β : Type*} [Fintype α] [Fintype β]

def gap (p q : α → ℝ) : ℝ := ∑ a, |p a - q a|

theorem gap_triangle (p q r : α → ℝ) : gap p r ≤ gap p q + gap q r := by
  rw [gap, gap, gap, ← sum_add_distrib]
  exact sum_le_sum (fun i _ => abs_sub_le _ _ _)

/-- A continuation with discard. A deterministic continuation corresponds
to at most one nonzero coefficient per row. -/
structure Kernel (α β : Type*) [Fintype β] where
  weight : α → β → ℝ
  pos : ∀ a b, 0 ≤ weight a b
  total : ∀ a, ∑ b, weight a b ≤ 1

def send (K : Kernel α β) (p : α → ℝ) (b : β) : ℝ :=
  ∑ a, p a * K.weight a b

theorem contraction (K : Kernel α β) (p q : α → ℝ) :
    gap (send K p) (send K q) ≤ gap p q := by
  unfold gap send
  simp only [← sum_sub_distrib, ← sub_mul]
  refine (sum_le_sum fun b _ => abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg (K.pos _ _)]
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  rw [← mul_sum]
  exact mul_le_of_le_one_right (abs_nonneg _) (K.total a)

/-- Compare conditionally on the prefix with its original weight.
The output index may forget which prefix has been used. -/
theorem mixing (w : α → ℝ) (p q : α → β → ℝ) {b : ℝ}
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a ≤ 1) (hb : 0 ≤ b)
    (he : ∀ a, gap (p a) (q a) ≤ b) :
    gap (fun y => ∑ a, w a * p a y) (fun y => ∑ a, w a * q a y) ≤ b := by
  unfold gap
  simp only [← sum_sub_distrib, ← mul_sub]
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg (hw _)]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_of_le_one_left hb hm)
  rw [sum_mul]
  apply sum_le_sum
  intro a _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (he a) (hw a)

/-- All record and state spaces can be embedded in a single finite type,
using zero on indices outside the current range. -/
theorem accumulate (K : ℕ → Kernel α α) (p q : ℕ → α → ℝ)
    (cost : ℕ → ℝ) (J : ℕ) (hp : ∀ j < J, p (j+1) = send (K j) (p j))
    (hq : ∀ j < J, gap (send (K j) (q j)) (q (j+1)) ≤ cost j) :
    gap (p J) (q J) ≤ gap (p 0) (q 0) + ∑ j ∈ range J, cost j := by
  induction J with
  | zero => simp
  | succ J ih =>
    have ht := ih (fun j hj => hp j (by omega)) (fun j hj => hq j (by omega))
    rw [hp J (by omega), sum_range_succ, ← add_assoc]
    exact (gap_triangle _ _ _).trans
      (add_le_add ((contraction _ _ _).trans ht) (hq J (by omega)))

theorem gap_omissions {p q : α → ℝ} (h : ∀ a, p a ≤ q a) (hq : ∑ a, q a = 1) :
    gap p q = 1 - ∑ a, p a := by
  rw [← hq, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (h a))]

/-- Control lost grid mass from lost model mass, then restore both omissions. -/
theorem restore (p q P Q : α → ℝ) (hp : ∀ a, p a ≤ P a) (hq : ∀ a, q a ≤ Q a)
    (hP : ∑ a, P a = 1) (hQ : ∑ a, Q a = 1) :
    1 - (∑ a, p a) ≤ 1 - (∑ a, q a) + gap p q ∧
    gap P Q ≤ 2 * (1 - (∑ a, q a) + gap p q) := by
  have h : 1 - (∑ a, p a) ≤ 1 - (∑ a, q a) + gap p q := by
    have he := abs_sum_le_sum_abs (fun a => p a - q a) univ
    rw [sum_sub_distrib, abs_le] at he
    unfold gap
    linarith
  refine ⟨h, ?_⟩
  have hl := gap_omissions hp hP
  have hr := gap_omissions hq hQ
  have hs : gap P p = gap p P := sum_congr rfl fun _ _ => abs_sub_comm _ _
  linarith [gap_triangle P p Q, gap_triangle p q Q]

end Transfer
end
end PierceResidues
