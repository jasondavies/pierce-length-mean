import PierceMean.Defs

/-! # Basic properties of the remainder chain (paper, Lemma 4) -/

namespace PierceMean

lemma len_zero (a : ℕ) : len a 0 = 0 := by sorry

lemma len_pos_eq {a m : ℕ} (hm : 0 < m) : len a m = len a (a % m) + 1 := by sorry

/-- The chain is positive before index `len a b`. -/
lemma rem_pos_of_lt_len {a b i : ℕ} (hi : i < len a b) : 0 < rem a b i := by sorry

/-- The chain vanishes at index `len a b`. -/
lemma rem_len (a b : ℕ) : rem a b (len a b) = 0 := by sorry

/-- Remainders are bounded by `b` before termination. -/
lemma rem_le_of_le_len {a b i : ℕ} (hi : i ≤ len a b) : rem a b i ≤ b := by sorry

/-- `m_{i+1} (q_i + 1) ≤ a`. -/
lemma rem_succ_mul_le {a b i : ℕ} (hi : i < len a b) :
    rem a b (i + 1) * (digit a b i + 1) ≤ a := by sorry

/-- Digits are positive (for `b ≤ a`). -/
lemma digit_pos {a b i : ℕ} (hba : b ≤ a) (hi : i < len a b) : 0 < digit a b i := by sorry

/-- Digits are at most `a`. -/
lemma digit_le {a b i : ℕ} (hi : i < len a b) : digit a b i ≤ a := by sorry

/-- Digits strictly increase (Lemma 4(i)). -/
lemma digit_lt_digit {a b i : ℕ} (hi : i + 1 < len a b) : digit a b i < digit a b (i + 1) := by
  sorry

lemma digit_strictMonoOn {a b i j : ℕ} (hij : i < j) (hj : j < len a b) :
    digit a b i < digit a b j := by sorry

/-- The convergent identity (Lemma 4(ii)), valid for every `i`. -/
lemma conv_identity (a b i : ℕ) :
    (a : ℤ) * cP (digit a b) i - b * cQ (digit a b) i = (-1) ^ (i + 1) * rem a b i := by sorry

lemma cQ_congr {q q' : ℕ → ℕ} {k : ℕ} (h : ∀ i < k, q i = q' i) : cQ q k = cQ q' k := by sorry

lemma cP_congr {q q' : ℕ → ℕ} {k : ℕ} (h : ∀ i < k, q i = q' i) : cP q k = cP q' k := by sorry

lemma pre_length (a b k : ℕ) : (pre a b k).length = k := by sorry

lemma pre_succ (a b k : ℕ) : pre a b (k + 1) = pre a b k ++ [digit a b k] := by sorry

lemma pre_getD {a b k i : ℕ} (hi : i < k) : (pre a b k).getD i 0 = digit a b i := by sorry

lemma cQ_eq_prod (a b k : ℕ) : cQ (digit a b) k = (((pre a b k).prod : ℕ) : ℤ) := by sorry

/-- The digits of `b / a` form a strictly increasing chain of positive integers. -/
lemma pre_isChain {a b k : ℕ} (hba : b ≤ a) (hk : k ≤ len a b) :
    List.IsChain (· < ·) (0 :: pre a b k) := by sorry

lemma pre_getLastD {a b k : ℕ} (hk : 0 < k) : (pre a b k).getLastD 0 = digit a b (k - 1) := by
  sorry

/-- Prefixes of prefixes. -/
lemma pre_take {a b k l : ℕ} (h : l ≤ k) : (pre a b k).take l = pre a b l := by sorry

/-- For fixed `a`, the full digit string determines `b` (Lemma 4(ii)). -/
lemma eq_of_pre_len_eq {a b b' : ℕ} (hb : 1 ≤ b) (hb' : 1 ≤ b') (hba : b ≤ a) (hba' : b' ≤ a)
    (h : pre a b (len a b) = pre a b' (len a b')) : b = b' := by sorry

lemma len_pos {a b : ℕ} (hb : 1 ≤ b) : 1 ≤ len a b := by sorry

end PierceMean
