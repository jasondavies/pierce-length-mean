module

public import PierceLengthMean.Defs

/-! # Basic properties of the remainder chain (paper, Lemma 4) -/

@[expose] public section

namespace PierceLengthMean

lemma len_zero (a : ℕ) : len a 0 = 0 := by rw [len]

lemma len_pos_eq {a m : ℕ} (hm : 0 < m) : len a m = len a (a % m) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [len]

lemma rem_succ_eq (a b i : ℕ) : rem a b (i + 1) = rem a (a % b) i := by
  induction i with
  | zero => rfl
  | succ i ih => change a % rem a b (i + 1) = a % rem a (a % b) i; rw [ih]

/-- The chain is positive before index `len a b`. -/
lemma rem_pos_of_lt_len {a b i : ℕ} (hi : i < len a b) : 0 < rem a b i := by
  induction b using Nat.strong_induction_on generalizing i with
  | _ b ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [len_zero] at hi; omega
    · cases i with
      | zero => exact hb
      | succ j =>
        rw [len_pos_eq hb] at hi
        rw [rem_succ_eq]
        exact ih _ (Nat.mod_lt _ hb) (by omega)

/-- The chain vanishes at index `len a b`. -/
lemma rem_len (a b : ℕ) : rem a b (len a b) = 0 := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [len_zero]; rfl
    · rw [len_pos_eq hb, rem_succ_eq]
      exact ih _ (Nat.mod_lt _ hb)

lemma rem_succ_lt {a b i : ℕ} (hi : i < len a b) : rem a b (i + 1) < rem a b i :=
  Nat.mod_lt _ (rem_pos_of_lt_len hi)

/-- Remainders are bounded by `b` before termination. -/
lemma rem_le_of_le_len {a b i : ℕ} (hi : i ≤ len a b) : rem a b i ≤ b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have := rem_succ_lt (a := a) (b := b) (i := i) (by omega)
    have := ih (by omega)
    omega

/-- `m_{i+1} (q_i + 1) ≤ a`. -/
lemma rem_succ_mul_le {a b i : ℕ} (hi : i < len a b) :
    rem a b (i + 1) * (digit a b i + 1) ≤ a := by
  have hlt := rem_succ_lt hi
  have hd := Nat.div_add_mod a (rem a b i)
  change (a % rem a b i) * (a / rem a b i + 1) ≤ a
  have hlt' : a % rem a b i < rem a b i := hlt
  have : a % rem a b i * (a / rem a b i) ≤ rem a b i * (a / rem a b i) :=
    Nat.mul_le_mul_right _ hlt'.le
  nlinarith

/-- Digits are positive (for `b ≤ a`). -/
lemma digit_pos {a b i : ℕ} (hba : b ≤ a) (hi : i < len a b) : 0 < digit a b i :=
  Nat.div_pos (le_trans (rem_le_of_le_len hi.le) hba) (rem_pos_of_lt_len hi)

/-- Digits are at most `a`. -/
lemma digit_le (a b i : ℕ) : digit a b i ≤ a := Nat.div_le_self _ _

/-- Digits strictly increase (Lemma 4(i)). -/
lemma digit_lt_digit {a b i : ℕ} (hi : i + 1 < len a b) : digit a b i < digit a b (i + 1) := by
  have h1 := rem_succ_mul_le (a := a) (b := b) (i := i) (by omega)
  have hpos := rem_pos_of_lt_len hi
  change digit a b i < a / rem a b (i + 1)
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hpos, mul_comm]
  exact h1

lemma digit_strictMonoOn {a b i j : ℕ} (hij : i < j) (hj : j < len a b) :
    digit a b i < digit a b j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := digit_lt_digit (a := a) (b := b) (i := j) hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h' | rfl
    · exact lt_trans (ih h' (by omega)) h
    · exact h

/-- The convergent identity (Lemma 4(ii)), valid for every `i`. -/
lemma conv_identity (a b i : ℕ) :
    (a : ℤ) * cP (digit a b) i - b * cQ (digit a b) i = (-1) ^ (i + 1) * rem a b i := by
  induction i with
  | zero => simp [cP, cQ, rem]
  | succ i ih =>
    have h : (a : ℤ) = (digit a b i : ℤ) * rem a b i + rem a b (i + 1) := by
      have := Nat.div_add_mod a (rem a b i)
      simp only [digit, rem]
      rw [mul_comm]; exact_mod_cast this.symm
    simp only [cP, cQ]
    linear_combination (digit a b i : ℤ) * ih + (-1) ^ i * h

lemma cQ_congr {q q' : ℕ → ℕ} {k : ℕ} (h : ∀ i < k, q i = q' i) : cQ q k = cQ q' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [cQ]
    rw [h k (by omega), ih (fun i hi => h i (by omega))]

lemma cP_congr {q q' : ℕ → ℕ} {k : ℕ} (h : ∀ i < k, q i = q' i) : cP q k = cP q' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [cP]
    rw [h k (by omega), ih (fun i hi => h i (by omega))]

lemma cQ_getD_prod (p : List ℕ) : cQ (fun i => p.getD i 0) p.length = ((p.prod : ℕ) : ℤ) := by
  induction p using List.reverseRecOn with
  | nil => simp [cQ]
  | append_singleton l x ih =>
    rw [List.length_append, List.length_singleton, cQ]
    have h1 : cQ (fun i => (l ++ [x]).getD i 0) l.length = cQ (fun i => l.getD i 0) l.length := by
      apply cQ_congr
      intro i hi
      simp [List.getElem?_append_left hi]
    rw [h1, ih]
    simp [List.prod_append, mul_comm]

lemma pre_length (a b k : ℕ) : (pre a b k).length = k := by simp [pre]

lemma pre_succ (a b k : ℕ) : pre a b (k + 1) = pre a b k ++ [digit a b k] := by
  simp [pre, List.range_succ]

lemma pre_getD {a b k i : ℕ} (hi : i < k) : (pre a b k).getD i 0 = digit a b i := by
  simp [pre, List.getD_eq_getElem?_getD, hi]

/-- The digits of `b / a` form a strictly increasing chain of positive integers. -/
lemma pre_isChain {a b k : ℕ} (hba : b ≤ a) (hk : k ≤ len a b) :
    List.IsChain (· < ·) (0 :: pre a b k) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [List.length_cons, pre_length] at hi
  cases i with
  | zero =>
    simp only [pre, List.getElem_cons_zero, zero_add, List.getElem_cons_succ, List.getElem_map,
      List.getElem_range]
    exact digit_pos hba (by omega)
  | succ j =>
    simp only [pre, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
    exact digit_lt_digit (by omega)

lemma pre_getLastD {a b k : ℕ} (hk : 0 < k) : (pre a b k).getLastD 0 = digit a b (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pre_succ]
  simp

lemma cQ_pos {q : ℕ → ℕ} {k : ℕ} (h : ∀ i < k, 0 < q i) : 0 < cQ q k := by
  induction k with
  | zero => simp [cQ]
  | succ k ih =>
    simp only [cQ]
    have := h k (by omega)
    have := ih (fun i hi => h i (by omega))
    positivity

/-- For fixed `a`, the full digit string determines `b` (Lemma 4(ii)). -/
lemma eq_of_pre_len_eq {a b b' : ℕ} (hba : b ≤ a)
    (h : pre a b (len a b) = pre a b' (len a b')) : b = b' := by
  have hL : len a b = len a b' := by
    have := congrArg List.length h; simpa [pre_length] using this
  have hd : ∀ i < len a b, digit a b i = digit a b' i := by
    intro i hi
    rw [← pre_getD hi, ← pre_getD (b := b') (hL ▸ hi), h]
  have hQ := cQ_congr hd
  have hP := cP_congr hd
  have e1 := conv_identity a b (len a b)
  have e2 := conv_identity a b' (len a b')
  rw [rem_len] at e1 e2
  rw [← hL, ← hQ, ← hP] at e2
  have hQpos : 0 < cQ (digit a b) (len a b) :=
    cQ_pos (fun i hi => by exact_mod_cast digit_pos hba hi)
  have : (b : ℤ) * cQ (digit a b) (len a b) = b' * cQ (digit a b) (len a b) := by
    simp at e1 e2; linarith
  have := mul_right_cancel₀ hQpos.ne' this
  exact_mod_cast this

lemma len_pos {a b : ℕ} (hb : 1 ≤ b) : 1 ≤ len a b := by
  rw [len_pos_eq hb]; omega

end PierceLengthMean
