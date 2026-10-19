module

public import PierceLengthMean.Chain

@[expose] public section

/-! # Counting numerators in cylinders

The integer form of "an interval of length `ℓ` contains at most `aℓ + 1` fractions with
denominator `a`" (upper bound), and the exact description of cylinders (lower bound).
-/

namespace PierceLengthMean

lemma card_le_of_window (S : Finset ℤ) (Q : ℝ) (hQ : 0 < Q) (c lo hi : ℝ) (hlh : lo ≤ hi)
    (h : ∀ x ∈ S, lo ≤ Q * x - c ∧ Q * x - c ≤ hi) :
    (S.card : ℝ) ≤ (hi - lo) / Q + 1 := by
  have hsub : S ⊆ Finset.Icc ⌈(lo + c) / Q⌉ ⌊(hi + c) / Q⌋ := by
    intro x hx
    obtain ⟨h1, h2⟩ := h x hx
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hQ, le_div_iff₀ hQ]
    constructor <;> linarith
  have h1 : (S.card : ℝ) ≤ ((Finset.Icc ⌈(lo + c) / Q⌉ ⌊(hi + c) / Q⌋).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  rw [Int.card_Icc] at h1
  have h2 : (((⌊(hi + c) / Q⌋ + 1 - ⌈(lo + c) / Q⌉).toNat : ℤ) : ℝ) =
      max ((⌊(hi + c) / Q⌋ + 1 - ⌈(lo + c) / Q⌉ : ℤ) : ℝ) 0 := by
    rw [Int.toNat_eq_max]; push_cast; rfl
  have h3 : ((⌊(hi + c) / Q⌋ + 1 - ⌈(lo + c) / Q⌉ : ℤ) : ℝ) ≤ (hi - lo) / Q + 1 := by
    push_cast
    have := Int.floor_le ((hi + c) / Q)
    have := Int.le_ceil ((lo + c) / Q)
    have e : (hi - lo) / Q = (hi + c) / Q - (lo + c) / Q := by ring
    linarith
  have h4 : 0 ≤ (hi - lo) / Q + 1 := by
    have : 0 ≤ (hi - lo) / Q := div_nonneg (by linarith) hQ.le
    linarith
  have h5 : (((⌊(hi + c) / Q⌋ + 1 - ⌈(lo + c) / Q⌉).toNat : ℕ) : ℝ) =
      (((⌊(hi + c) / Q⌋ + 1 - ⌈(lo + c) / Q⌉).toNat : ℤ) : ℝ) := rfl
  rw [h5, h2] at h1
  exact h1.trans (max_le h3 h4)

lemma card_Icc_window_ge (c ℓ Q : ℝ) :
    ℓ / Q - 1 ≤ ((Finset.Icc (⌊c / Q⌋ + 1) (⌈(c + ℓ) / Q⌉ - 1)).card : ℝ) := by
  rw [Int.card_Icc]
  have h5 : (((⌈(c + ℓ) / Q⌉ - 1 + 1 - (⌊c / Q⌋ + 1)).toNat : ℕ) : ℝ) =
      (((⌈(c + ℓ) / Q⌉ - 1 + 1 - (⌊c / Q⌋ + 1)).toNat : ℤ) : ℝ) := rfl
  rw [h5]
  have h6 : ((⌈(c + ℓ) / Q⌉ - 1 + 1 - (⌊c / Q⌋ + 1) : ℤ) : ℝ) ≤
      (((⌈(c + ℓ) / Q⌉ - 1 + 1 - (⌊c / Q⌋ + 1)).toNat : ℤ) : ℝ) := by
    exact_mod_cast Int.self_le_toNat _
  refine le_trans ?_ h6
  push_cast
  have := Int.floor_le (c / Q)
  have := Int.le_ceil ((c + ℓ) / Q)
  have e : ℓ / Q = (c + ℓ) / Q - c / Q := by ring
  linarith


lemma window_pre_prod_pos {a b k : ℕ} (hba : b ≤ a) (hk : k ≤ len a b) :
    0 < (pre a b k).prod := by
  apply List.prod_pos
  intro x hx
  simp only [pre, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact digit_pos hba (by omega)

/-- Numerators whose first digits are `p` and whose next digit lies in `(T, U]` number at most
`(a / ∏ p) (1/(T+1) - 1/(U+1)) + 1`. -/
theorem window_card_le (a : ℕ) (p : List ℕ) (T U : ℕ) (hTU : T ≤ U) :
    ((((Finset.Icc 1 a).filter fun b => p.length < len a b ∧ pre a b p.length = p ∧
        T < digit a b p.length ∧ digit a b p.length ≤ U).card : ℕ) : ℝ) ≤
      a / (p.prod : ℝ) * (1 / ((T : ℝ) + 1) - 1 / ((U : ℝ) + 1)) + 1 := by
  set F := (Finset.Icc 1 a).filter fun b => p.length < len a b ∧ pre a b p.length = p ∧
        T < digit a b p.length ∧ digit a b p.length ≤ U with hF
  set k := p.length with hk
  by_cases hQ0 : p.prod = 0
  · have : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      rw [hF, Finset.mem_filter, Finset.mem_Icc] at hb
      obtain ⟨⟨_, hba⟩, hlen, hpre, _⟩ := hb
      have := window_pre_prod_pos (k := k) hba hlen.le
      rw [hpre] at this
      omega
    rw [this, hQ0]; simp
  have hQ : (0 : ℝ) < p.prod := by exact_mod_cast Nat.pos_of_ne_zero hQ0
  set P := cP (fun i => p.getD i 0) k with hP
  set S := F.image (fun b : ℕ => (-1 : ℤ) ^ k * b) with hS
  have hinj : Set.InjOn (fun b : ℕ => (-1 : ℤ) ^ k * b) F := by
    intro x _ y _ hxy
    have : ((x : ℤ)) = y := mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hxy
    exact_mod_cast this
  have hcard : S.card = F.card := Finset.card_image_of_injOn hinj
  have hlh : (a : ℝ) / ((U : ℝ) + 1) ≤ a / ((T : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast Nat.succ_le_succ hTU
  have key := card_le_of_window S (p.prod : ℝ) hQ ((((-1 : ℤ) ^ k * a * P : ℤ)) : ℝ)
    (a / ((U : ℝ) + 1)) (a / ((T : ℝ) + 1)) hlh ?_
  · rw [← hcard]
    refine key.trans (le_of_eq ?_)
    field_simp
  intro x hx
  rw [hS, Finset.mem_image] at hx
  obtain ⟨b, hb, rfl⟩ := hx
  rw [hF, Finset.mem_filter, Finset.mem_Icc] at hb
  obtain ⟨⟨_, hba⟩, hlen, hpre, hT, hU⟩ := hb
  have hconv := conv_identity a b k
  have hcQ : cQ (digit a b) k = ((p.prod : ℕ) : ℤ) := by rw [cQ_eq_prod, hpre]
  have hcP : cP (digit a b) k = P := by
    apply cP_congr
    intro i hi
    rw [← pre_getD hi, hpre]
  rw [hcQ, hcP] at hconv
  have hsq : ((-1 : ℤ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hval : (p.prod : ℤ) * ((-1 : ℤ) ^ k * b) - (-1 : ℤ) ^ k * a * P = rem a b k := by
    linear_combination (-(-1 : ℤ) ^ k) * hconv + (rem a b k : ℤ) * hsq
  have hvalR : (p.prod : ℝ) * ((((-1 : ℤ) ^ k * b : ℤ)) : ℝ) -
      (((-1 : ℤ) ^ k * a * P : ℤ) : ℝ) = (rem a b k : ℝ) := by
    rw [← Int.cast_natCast (R := ℝ) p.prod, ← Int.cast_mul, ← Int.cast_sub, hval,
      Int.cast_natCast]
  rw [hvalR]
  have hr : 0 < rem a b k := rem_pos_of_lt_len hlen
  have h1 : (T + 1) * rem a b k ≤ a := (Nat.le_div_iff_mul_le hr).mp hT
  have h2 : a < (U + 1) * rem a b k := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hU)
  have h1' : ((T : ℝ) + 1) * rem a b k ≤ a := by exact_mod_cast h1
  have h2' : (a : ℝ) ≤ ((U : ℝ) + 1) * rem a b k := by exact_mod_cast h2.le
  constructor
  · rw [div_le_iff₀ (by positivity)]; linarith
  · rw [le_div_iff₀ (by positivity)]; linarith

lemma cQ_getD_prod :
    ∀ p : List ℕ, cQ (fun i => p.getD i 0) p.length = ((p.prod : ℕ) : ℤ) := by
  intro p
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

/-- The signed remainders `μ_i = (-1)^i (B Q_i - a P_i)` attached to a digit string. -/
def cylMu (a : ℕ) (q : ℕ → ℕ) (B : ℤ) (i : ℕ) : ℤ :=
  (-1) ^ i * (B * cQ q i - a * cP q i)

lemma cylMu_zero (a : ℕ) (q : ℕ → ℕ) (B : ℤ) : cylMu a q B 0 = B := by
  simp [cylMu, cQ, cP]

lemma cylMu_succ (a : ℕ) (q : ℕ → ℕ) (B : ℤ) (i : ℕ) :
    cylMu a q B (i + 1) = a - q i * cylMu a q B i := by
  have hsq : ((-1 : ℤ) ^ i) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  simp only [cylMu, cQ, cP, pow_succ]
  linear_combination (a : ℤ) * hsq

lemma step_arith (a m n q : ℤ) (hq : 0 < q) (hrec : n = a - q * m) (hn : 0 < n)
    (hlt : n * (q + 1) < a) : 0 < m ∧ q * m < a ∧ a < (q + 1) * m := by
  have h1 : q * m < a := by linarith
  have h2 : 0 < q * m := by nlinarith
  have hm : 0 < m := by
    by_contra h
    push Not at h
    nlinarith
  refine ⟨hm, h1, ?_⟩
  by_contra h
  push Not at h
  nlinarith [mul_le_mul_of_nonneg_left h hq.le]

lemma cyl_mem (a : ℕ) (p : List ℕ) (hp : List.IsChain (· < ·) (0 :: p)) (hne : p ≠ [])
    (B : ℤ) (h0 : 0 < cylMu a (fun i => p.getD i 0) B p.length)
    (h1 : cylMu a (fun i => p.getD i 0) B p.length * ((p.getLast hne : ℤ) + 1) < a) :
    0 < B ∧ B ≤ a ∧ p.length ≤ len a B.toNat ∧ pre a B.toNat p.length = p := by
  set q : ℕ → ℕ := fun i => p.getD i 0 with hq
  set k := p.length with hk
  have hkpos : 0 < k := List.length_pos_iff.mpr hne
  have hqpos : ∀ i < k, 0 < q i := by
    intro i hi
    have := hp.getElem i (by simp; omega)
    simp only [List.getElem_cons_succ] at this
    simp only [hq, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD, Option.getD_some]
    exact lt_of_le_of_lt (Nat.zero_le _) this
  have hqinc : ∀ i, i + 1 < k → q i < q (i + 1) := by
    intro i hi
    have := hp.getElem (i + 1) (by simp; omega)
    simp only [List.getElem_cons_succ] at this
    simp only [hq, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD, Option.getD_some,
      List.getElem?_eq_getElem (show i < p.length by omega)]
    exact this
  have hlast : p.getLast hne = q (k - 1) := by
    rw [List.getLast_eq_getElem, hq]
    simp only [hk, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show p.length - 1 < p.length by omega), Option.getD_some]
  set μ := cylMu a q B with hμ
  have hD : ∀ d i, i + 1 + d = k → 0 < μ (i + 1) ∧ μ (i + 1) * (q i + 1) < a := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hi' : i = k - 1 := by omega
      have hi'' : i + 1 = k := by omega
      rw [hi'', hi', ← hlast]
      exact ⟨h0, by exact_mod_cast h1⟩
    | succ d ih =>
      intro i hi
      obtain ⟨ha, hb⟩ := ih (i + 1) (by omega)
      have hq1 : (0 : ℤ) < q (i + 1) := by exact_mod_cast hqpos (i + 1) (by omega)
      obtain ⟨hm, hlt, _⟩ := step_arith a (μ (i + 1)) (μ (i + 1 + 1)) (q (i + 1)) hq1
        (cylMu_succ a q B (i + 1)) ha (by exact_mod_cast hb)
      refine ⟨hm, ?_⟩
      have hinc : ((q i : ℤ) + 1) ≤ q (i + 1) := by exact_mod_cast hqinc i (by omega)
      nlinarith
  have hE : ∀ i < k, 0 < μ i ∧ q i * μ i < a ∧ a < (q i + 1) * μ i ∧ 0 < μ (i + 1) := by
    intro i hi
    obtain ⟨ha, hb⟩ := hD (k - 1 - i) i (by omega)
    have hq1 : (0 : ℤ) < q i := by exact_mod_cast hqpos i hi
    obtain ⟨h1, h2, h3⟩ := step_arith a (μ i) (μ (i + 1)) (q i) hq1 (cylMu_succ a q B i) ha
      (by exact_mod_cast hb)
    exact ⟨h1, h2, h3, ha⟩
  have hB : 0 < B := by
    have := (hE 0 hkpos).1
    rwa [hμ, cylMu_zero] at this
  set b := B.toNat with hbdef
  have hb : (b : ℤ) = B := Int.toNat_of_nonneg hB.le
  have hF : ∀ i ≤ k, (rem a b i : ℤ) = μ i := by
    intro i
    induction i with
    | zero => intro _; simp [rem, hμ, cylMu_zero, hb]
    | succ i ih =>
      intro hi
      obtain ⟨hm, _, h3, hn⟩ := hE i (by omega)
      have hrec := cylMu_succ a q B i
      rw [← hμ] at hrec
      have ha : (a : ℤ) = μ (i + 1) + μ i * q i := by linarith
      rw [rem, Int.natCast_mod, ih (by omega), ha, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt hn.le (by nlinarith)
  have hG : ∀ i < k, digit a b i = q i := by
    intro i hi
    obtain ⟨hm, _, h3, hn⟩ := hE i hi
    have hrec := cylMu_succ a q B i
    rw [← hμ] at hrec
    have ha : (a : ℤ) = μ (i + 1) + μ i * q i := by linarith
    have : (digit a b i : ℤ) = q i := by
      rw [digit, Int.natCast_div, hF i hi.le, ha, Int.add_mul_ediv_left _ _ hm.ne',
        Int.ediv_eq_zero_of_lt hn.le (by nlinarith)]
      simp
    exact_mod_cast this
  refine ⟨hB, ?_, ?_, ?_⟩
  · obtain ⟨hm, h2, _⟩ := hE 0 hkpos
    have hq0 : (1 : ℤ) ≤ q 0 := by exact_mod_cast hqpos 0 hkpos
    rw [hμ, cylMu_zero] at hm h2
    nlinarith
  · by_contra hcon
    push Not at hcon
    have h := hF (len a b) hcon.le
    rw [rem_len] at h
    have := (hE (len a b) hcon).1
    omega
  · apply List.ext_getElem
    · rw [pre_length]
    · intro n h1 h2
      simp only [pre, List.getElem_map, List.getElem_range]
      rw [hG n (by simpa [pre_length] using h1), hq]
      simp [List.getElem?_eq_getElem h2]

/-- Every cylinder of a strictly increasing string of positive integers contains at least
`a · |C(p)| - 1` numerators, where `|C(p)| = 1 / (∏ p · (last p + 1))`. -/
theorem cyl_card_ge (a : ℕ) (p : List ℕ) (hp : List.IsChain (· < ·) (0 :: p))
    (hne : p ≠ []) :
    (a : ℝ) / ((p.prod : ℝ) * ((p.getLast hne : ℝ) + 1)) - 1 ≤
      ((((Finset.Icc 1 a).filter fun b =>
        p.length ≤ len a b ∧ pre a b p.length = p).card : ℕ) : ℝ) := by
  set k := p.length with hk
  set q : ℕ → ℕ := fun i => p.getD i 0 with hq
  have hmem : ∀ x ∈ p, 0 < x := by
    have := List.isChain_iff_pairwise.mp hp
    exact (List.pairwise_cons.mp this).1
  have hQ' : 0 < p.prod := List.prod_pos hmem
  obtain ⟨N, hN⟩ : ∃ N, p.prod = N := ⟨_, rfl⟩
  rw [hN] at hQ' ⊢
  have hQ : (0 : ℝ) < N := by exact_mod_cast hQ'
  set Q : ℝ := (N : ℝ) with hQdef
  set P := cP q k with hP
  set c : ℤ := (-1 : ℤ) ^ k * a * P with hc
  set ℓ : ℝ := a / ((p.getLast hne : ℝ) + 1) with hℓ
  have hsq : ((-1 : ℤ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hcQ : cQ q k = (N : ℤ) := by rw [← hN]; exact cQ_getD_prod p
  have hmu : ∀ x : ℤ, cylMu a q ((-1) ^ k * x) k = (N : ℤ) * x - c := by
    intro x
    simp only [cylMu, hc, hP]
    rw [hcQ]
    linear_combination (x * (N : ℤ)) * hsq
  have hgood : ∀ x ∈ Finset.Icc (⌊(c : ℝ) / Q⌋ + 1) (⌈((c : ℝ) + ℓ) / Q⌉ - 1),
      0 < (-1 : ℤ) ^ k * x ∧ (-1 : ℤ) ^ k * x ≤ a ∧
        k ≤ len a ((-1 : ℤ) ^ k * x).toNat ∧ pre a ((-1 : ℤ) ^ k * x).toNat k = p := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    have hx1 : ⌊(c : ℝ) / Q⌋ < x := by omega
    have hx2 : x < ⌈((c : ℝ) + ℓ) / Q⌉ := by omega
    rw [Int.floor_lt, div_lt_iff₀ hQ] at hx1
    rw [Int.lt_ceil, lt_div_iff₀ hQ] at hx2
    apply cyl_mem a p hp hne
    · rw [hmu]
      have : (c : ℝ) < (N : ℤ) * x := by push_cast; linarith
      have : c < (N : ℤ) * x := by exact_mod_cast this
      linarith
    · rw [hmu]
      have hl : (0 : ℝ) < (p.getLast hne : ℝ) + 1 := by positivity
      have : ((N : ℝ) * x - c) * ((p.getLast hne : ℝ) + 1) < a := by
        rw [← lt_div_iff₀ hl]
        rw [hQdef] at hx2
        linarith
      exact_mod_cast this
  have hcard := card_Icc_window_ge (c : ℝ) ℓ Q
  have heq : (a : ℝ) / ((N : ℝ) * ((p.getLast hne : ℝ) + 1)) = ℓ / Q := by
    rw [hℓ, hQdef, div_div, mul_comm]
  rw [heq]
  refine hcard.trans ?_
  have := Finset.card_le_card_of_injOn (fun x : ℤ => ((-1 : ℤ) ^ k * x).toNat)
    (s := Finset.Icc (⌊(c : ℝ) / Q⌋ + 1) (⌈((c : ℝ) + ℓ) / Q⌉ - 1))
    (t := (Finset.Icc 1 a).filter fun b => p.length ≤ len a b ∧ pre a b p.length = p) ?_ ?_
  · exact_mod_cast this
  · intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := hgood x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, h3, h4⟩
  · intro x hx y hy hxy
    obtain ⟨h1, -⟩ := hgood x hx
    obtain ⟨h1', -⟩ := hgood y hy
    simp only at hxy
    have : (-1 : ℤ) ^ k * x = (-1 : ℤ) ^ k * y := by omega
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) this

end PierceLengthMean
