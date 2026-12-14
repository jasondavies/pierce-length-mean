module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import PierceLengthMean.Defs

/-! # Strictly increasing digit strings with bounded product (paper, Lemma 6) -/

@[expose] public section

namespace PierceLengthMean

lemma key_ineq (x ε : ℝ) (hx : 0 < x) (hε : 0 < ε) :
    ε * (x + 1) ^ (-(1 + ε)) ≤ x ^ (-ε) - (x + 1) ^ (-ε) := by
  set y := x + 1 with hy_def
  have hy : 0 < y := by rw [hy_def]; linarith
  have h1 : 1 / y ≤ Real.log (y / x) := by
    have := Real.log_le_sub_one_of_pos (show 0 < x / y by positivity)
    rw [Real.log_div hx.ne' hy.ne'] at this
    rw [Real.log_div hy.ne' hx.ne']
    have h : x / y - 1 = -(1 / y) := by field_simp; rw [hy_def]; ring
    linarith
  have h2 : 1 + ε / y ≤ (y / x) ^ ε := by
    rw [Real.rpow_def_of_pos (by positivity)]
    have := Real.add_one_le_exp (Real.log (y / x) * ε)
    have h3 : ε / y ≤ Real.log (y / x) * ε := by
      rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_right h1 hε.le
    linarith
  have h3 : x ^ (-ε) = y ^ (-ε) * (y / x) ^ ε := by
    rw [Real.div_rpow hy.le hx.le, Real.rpow_neg hx.le, Real.rpow_neg hy.le]
    have : 0 < x ^ ε := by positivity
    have : 0 < y ^ ε := by positivity
    field_simp
  have h4 : y ^ (-(1 + ε)) = y ^ (-ε) / y := by
    rw [show -(1 + ε) = -ε + -1 by ring, Real.rpow_add hy, Real.rpow_neg_one]; ring
  rw [h3, h4]
  have h5 : 0 < y ^ (-ε) := by positivity
  calc ε * (y ^ (-ε) / y) = y ^ (-ε) * (ε / y) := by ring
    _ ≤ y ^ (-ε) * ((y / x) ^ ε - 1) := mul_le_mul_of_nonneg_left (by linarith) h5.le
    _ = _ := by ring

lemma sum_rpow_le_aux (ε : ℝ) (hε : 0 < ε) : ∀ N : ℕ, 1 ≤ N →
    ∑ m ∈ Finset.Ioc 0 N, (m : ℝ) ^ (-(1 + ε)) ≤ 1 + 1 / ε - (N : ℝ) ^ (-ε) / ε := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have hk := key_ineq (N : ℝ) ε (by exact_mod_cast hN) hε
    push_cast
    have hk' : ((N : ℝ) + 1) ^ (-(1 + ε)) ≤
        (N : ℝ) ^ (-ε) / ε - ((N : ℝ) + 1) ^ (-ε) / ε := by
      rw [← sub_div, le_div_iff₀ hε]; linarith
    linarith

lemma sum_rpow_le (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∑ m ∈ Finset.Ioc 0 N, (m : ℝ) ^ (-(1 + ε)) ≤ 1 + 1 / ε := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Finset.Ioc_self, Finset.sum_empty]; positivity
  · have := sum_rpow_le_aux ε hε N hN
    have : 0 ≤ (N : ℝ) ^ (-ε) / ε := by positivity
    linarith

/-- Telescoping identity for `R(j) = ∏_{m ∈ Ioc j N} (1 + f m)`. -/
lemma prod_telescope (f : ℕ → ℝ) (N : ℕ) : ∀ k j : ℕ, N ≤ j + k →
    ∏ m ∈ Finset.Ioc j N, (1 + f m) =
      1 + ∑ m ∈ Finset.Ioc j N, f m * ∏ i ∈ Finset.Ioc m N, (1 + f i) := by
  intro k
  induction k with
  | zero => intro j hj; simp [Finset.Ioc_eq_empty_of_le (by omega : N ≤ j)]
  | succ k ih =>
    intro j hj
    by_cases hjN : N ≤ j
    · simp [Finset.Ioc_eq_empty_of_le hjN]
    · have h := ih (j + 1) (by omega)
      rw [← Finset.Icc_add_one_left_eq_Ioc, Finset.Icc_eq_cons_Ioc (by omega),
        Finset.prod_cons, Finset.sum_cons, h]
      ring

/-- `Str X j P n`: strictly increasing strings of integers `> j`, of length `< n`, whose product
times `P` is at most `X`. Built recursively by the first digit. -/
noncomputable def Str (X : ℝ) : ℕ → ℕ → ℕ → Finset (List ℕ)
  | _, _, 0 => ∅
  | j, P, n + 1 =>
      insert [] ((Finset.Ioc j ⌊X / (P : ℝ)⌋₊).biUnion fun m =>
        (Str X m (P * m) n).image (m :: ·))

lemma nil_mem_Str (X : ℝ) (j P n : ℕ) : [] ∈ Str X j P (n + 1) := by
  rw [Str]; exact Finset.mem_insert_self _ _

lemma cons_mem_Str {X : ℝ} {j P n m : ℕ} {p : List ℕ} :
    m :: p ∈ Str X j P (n + 1) ↔
      j < m ∧ m ≤ ⌊X / (P : ℝ)⌋₊ ∧ p ∈ Str X m (P * m) n := by
  rw [Str]
  simp only [Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion, Finset.mem_Ioc,
    Finset.mem_image, List.cons.injEq]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, b, hb, rfl, rfl⟩
    exact ⟨h1, h2, hb⟩
  · rintro ⟨h1, h2, hb⟩
    exact ⟨m, ⟨h1, h2⟩, p, hb, rfl, rfl⟩

/-- Every admissible string lies in `Str`. -/
theorem mem_Str (X : ℝ) :
    ∀ (p : List ℕ) (j P n : ℕ), 1 ≤ P → List.IsChain (· < ·) (j :: p) →
      p.length < n → (P : ℝ) * (p.prod : ℝ) ≤ X → p ∈ Str X j P n := by
  intro p
  induction p with
  | nil =>
    intro j P n _ _ hn _
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
    exact nil_mem_Str X j P n
  | cons m p ih =>
    intro j P n hP hc hn hX
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [List.isChain_cons_cons] at hc
    obtain ⟨hjm, hc⟩ := hc
    have hpos : ∀ a ∈ p, 0 < a := by
      intro a ha
      have := (List.isChain_iff_pairwise.1 hc)
      rw [List.pairwise_cons] at this
      have := this.1 a ha
      omega
    have hprod : 1 ≤ p.prod := List.prod_pos hpos
    have hprodR : (1 : ℝ) ≤ (p.prod : ℝ) := by exact_mod_cast hprod
    simp only [List.prod_cons, Nat.cast_mul] at hX
    have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
    have hm0 : (0 : ℝ) ≤ m := by positivity
    rw [cons_mem_Str]
    refine ⟨hjm, ?_, ?_⟩
    · apply Nat.le_floor
      rw [le_div_iff₀ hPpos]
      nlinarith [mul_nonneg hPpos.le hm0]
    · apply ih m (P * m) n (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))) hc
        (by simp at hn; omega)
      rw [Nat.cast_mul, mul_assoc]; exact hX

lemma Str_mono (X : ℝ) (j P n : ℕ) : Str X j P n ⊆ Str X j P (n + 1) := by
  induction n generalizing j P with
  | zero => simp [Str]
  | succ n ih =>
    intro p hp
    cases p with
    | nil => exact nil_mem_Str X j P _
    | cons m p =>
      rw [cons_mem_Str] at hp ⊢
      exact ⟨hp.1, hp.2.1, ih m (P * m) hp.2.2⟩

/-- Rankin's bound, in recursive form. -/
theorem card_Str_le (X ε : ℝ) (hε : 0 < ε) : ∀ (n j P : ℕ), 1 ≤ P → (P : ℝ) ≤ X →
    ((Str X j P n).card : ℝ) ≤
      (X / P) ^ (1 + ε) * ∏ m ∈ Finset.Ioc j ⌊X⌋₊, (1 + (m : ℝ) ^ (-(1 + ε))) := by
  have hRnn : ∀ k : ℕ, 0 ≤ ∏ m ∈ Finset.Ioc k ⌊X⌋₊, (1 + (m : ℝ) ^ (-(1 + ε))) :=
    fun k => Finset.prod_nonneg fun i _ => by positivity
  intro n
  induction n with
  | zero =>
    intro j P hP hPX
    simp only [Str, Finset.card_empty, Nat.cast_zero]
    have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
    have ha0 : 0 ≤ X / P := div_nonneg (le_trans hPpos.le hPX) hPpos.le
    exact mul_nonneg (Real.rpow_nonneg ha0 _) (hRnn j)
  | succ n ih =>
    intro j P hP hPX
    have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
    have hX0 : 0 ≤ X := le_trans hPpos.le hPX
    have ha1 : 1 ≤ X / P := (one_le_div hPpos).2 hPX
    have ha0 : 0 ≤ X / P := by linarith
    have hcard : (Str X j P (n + 1)).card ≤
        1 + ∑ m ∈ Finset.Ioc j ⌊X / (P : ℝ)⌋₊, (Str X m (P * m) n).card := by
      rw [Str]
      calc _ ≤ ((Finset.Ioc j ⌊X / (P : ℝ)⌋₊).biUnion
              fun m => (Str X m (P * m) n).image (m :: ·)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (∑ m ∈ Finset.Ioc j ⌊X / (P : ℝ)⌋₊,
              ((Str X m (P * m) n).image (m :: ·)).card) + 1 := by
            gcongr; exact Finset.card_biUnion_le
        _ ≤ (∑ m ∈ Finset.Ioc j ⌊X / (P : ℝ)⌋₊, (Str X m (P * m) n).card) + 1 := by
            exact Nat.add_le_add_right (Finset.sum_le_sum fun m _ => Finset.card_image_le) _
        _ = _ := by ring
    have hcardR : ((Str X j P (n + 1)).card : ℝ) ≤
        1 + ∑ m ∈ Finset.Ioc j ⌊X / (P : ℝ)⌋₊, ((Str X m (P * m) n).card : ℝ) := by
      exact_mod_cast hcard
    have hchild : ∀ m ∈ Finset.Ioc j ⌊X / (P : ℝ)⌋₊,
        ((Str X m (P * m) n).card : ℝ) ≤ (X / P) ^ (1 + ε) * ((m : ℝ) ^ (-(1 + ε)) *
          ∏ i ∈ Finset.Ioc m ⌊X⌋₊, (1 + (i : ℝ) ^ (-(1 + ε)))) := by
      intro m hm
      rw [Finset.mem_Ioc] at hm
      have hm1 : 1 ≤ m := by omega
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
      have hmR : (m : ℝ) ≤ X / P := (Nat.le_floor_iff ha0).1 hm.2
      have hPm : (P : ℝ) * m ≤ X := by rw [le_div_iff₀ hPpos] at hmR; linarith
      have := ih m (P * m) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
        (by push_cast; exact hPm)
      calc _ ≤ _ := this
        _ = _ := by
          rw [Nat.cast_mul, ← div_div, Real.div_rpow ha0 hm0.le, Real.rpow_neg hm0.le]
          ring
    have hTN : ⌊X / (P : ℝ)⌋₊ ≤ ⌊X⌋₊ :=
      Nat.floor_mono (div_le_self hX0 (by exact_mod_cast hP))
    have hsub : ∑ m ∈ Finset.Ioc j ⌊X / (P : ℝ)⌋₊, ((m : ℝ) ^ (-(1 + ε)) *
          ∏ i ∈ Finset.Ioc m ⌊X⌋₊, (1 + (i : ℝ) ^ (-(1 + ε)))) ≤
        ∑ m ∈ Finset.Ioc j ⌊X⌋₊, ((m : ℝ) ^ (-(1 + ε)) *
          ∏ i ∈ Finset.Ioc m ⌊X⌋₊, (1 + (i : ℝ) ^ (-(1 + ε)))) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hTN)
        fun m _ _ => mul_nonneg (by positivity) (hRnn m)
    have tele :=
      prod_telescope (fun m : ℕ => (m : ℝ) ^ (-(1 + ε))) ⌊X⌋₊ ⌊X⌋₊ j (by omega)
    have has : 1 ≤ (X / P) ^ (1 + ε) := Real.one_le_rpow ha1 (by linarith)
    calc ((Str X j P (n + 1)).card : ℝ)
        ≤ 1 + ∑ m ∈ Finset.Ioc j ⌊X / (P : ℝ)⌋₊, ((Str X m (P * m) n).card : ℝ) :=
          hcardR
      _ ≤ 1 + ∑ m ∈ Finset.Ioc j ⌊X / (P : ℝ)⌋₊,
          (X / P) ^ (1 + ε) * ((m : ℝ) ^ (-(1 + ε)) *
            ∏ i ∈ Finset.Ioc m ⌊X⌋₊, (1 + (i : ℝ) ^ (-(1 + ε)))) := by
          gcongr with m hm; exact hchild m hm
      _ ≤ (X / P) ^ (1 + ε) * 1 + (X / P) ^ (1 + ε) * ∑ m ∈ Finset.Ioc j ⌊X⌋₊,
          ((m : ℝ) ^ (-(1 + ε)) *
            ∏ i ∈ Finset.Ioc m ⌊X⌋₊, (1 + (i : ℝ) ^ (-(1 + ε)))) := by
          rw [← Finset.mul_sum]
          have h0 : 0 ≤ (X / P) ^ (1 + ε) := by linarith
          have := mul_le_mul_of_nonneg_left hsub h0
          linarith
      _ = _ := by rw [tele]; ring

/-- Lemma 6: `S(X) ≤ X^{1+ε} e^{1 + 1/ε}`. -/
theorem card_Str_le_exp (X ε : ℝ) (hε : 0 < ε) (hX : 1 ≤ X) (n : ℕ) :
    ((Str X 0 1 n).card : ℝ) ≤ X ^ (1 + ε) * Real.exp (1 + 1 / ε) := by
  have h := card_Str_le X ε hε n 0 1 le_rfl (by simpa using hX)
  simp only [Nat.cast_one, div_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc ∏ m ∈ Finset.Ioc 0 ⌊X⌋₊, (1 + (m : ℝ) ^ (-(1 + ε)))
      ≤ ∏ m ∈ Finset.Ioc 0 ⌊X⌋₊, Real.exp ((m : ℝ) ^ (-(1 + ε))) :=
        Finset.prod_le_prod₀ (fun i _ => by positivity)
          (fun i _ => by linarith [Real.add_one_le_exp ((i : ℝ) ^ (-(1 + ε)))])
    _ = Real.exp (∑ m ∈ Finset.Ioc 0 ⌊X⌋₊, (m : ℝ) ^ (-(1 + ε))) :=
      (Real.exp_sum _ _).symm
    _ ≤ Real.exp (1 + 1 / ε) := Real.exp_le_exp.2 (sum_rpow_le ε hε _)

end PierceLengthMean
