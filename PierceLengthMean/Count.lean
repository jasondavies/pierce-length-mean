module

public import PierceLengthMean.Window
public import PierceLengthMean.Potential

@[expose] public section

/-! # The counting lemmas (paper, Lemma 7 and the counting in Proposition 10) -/

namespace PierceLengthMean

/-! ## Helper lemmas -/

lemma cnt_pre_zero' (a b : ℕ) : pre a b 0 = [] := by simp [pre]

lemma cnt_mem_pre {a b k x : ℕ} : x ∈ pre a b k ↔ ∃ i < k, digit a b i = x := by
  simp [pre]

lemma cnt_pre_prod_pos {a b k : ℕ} (hba : b ≤ a) (hk : k ≤ len a b) :
    0 < (pre a b k).prod := by
  apply List.prod_pos
  intro x hx
  obtain ⟨i, hi, rfl⟩ := cnt_mem_pre.1 hx
  exact digit_pos hba (lt_of_lt_of_le hi hk)

lemma cnt_pre_prod_succ_real (a b k : ℕ) :
    ((pre a b (k+1)).prod : ℝ) = ((pre a b k).prod : ℝ) * (digit a b k : ℝ) := by
  rw [pre_succ, List.prod_append, List.prod_singleton]; push_cast; ring

lemma cnt_getLastD_lt_digit {a b k : ℕ} (hba : b ≤ a) (hk : k < len a b) :
    (pre a b k).getLastD 0 < digit a b k := by
  cases k with
  | zero => rw [cnt_pre_zero']; exact digit_pos hba hk
  | succ j => rw [pre_getLastD (Nat.succ_pos j)]; exact digit_lt_digit hk

lemma cnt_succ_le_digit {a b : ℕ} (hba : b ≤ a) :
    ∀ {i : ℕ}, i < len a b → i + 1 ≤ digit a b i
  | 0, hi => digit_pos hba hi
  | i + 1, hi => by
      have := cnt_succ_le_digit hba (i := i) (by omega)
      have := digit_lt_digit (a := a) (b := b) (i := i) hi
      omega

lemma cnt_first_cross {a b i : ℕ} {X : ℝ} (hX : 1 ≤ X)
    (h : X < ((pre a b (i+1)).prod : ℝ)) :
    ∃ k ≤ i, ((pre a b k).prod : ℝ) ≤ X ∧ X < ((pre a b (k+1)).prod : ℝ) := by
  classical
  obtain ⟨k, hk, hmin⟩ : ∃ k, X < ((pre a b (k+1)).prod : ℝ) ∧
      ∀ j < k, ¬ X < ((pre a b (j+1)).prod : ℝ) :=
    have he : ∃ k, X < ((pre a b (k+1)).prod : ℝ) := ⟨i, h⟩
    ⟨Nat.find he, Nat.find_spec he, fun j hj => Nat.find_min he hj⟩
  refine ⟨k, ?_, ?_, hk⟩
  · by_contra hc; exact hmin i (by omega) h
  · cases k with
    | zero => simp [cnt_pre_zero', hX]
    | succ j => exact not_lt.1 (hmin j (Nat.lt_succ_self j))

lemma cnt_max_lt_digit {a b k : ℕ} {X : ℝ} (hX : 0 ≤ X) (hba : b ≤ a) (hk : k < len a b)
    (hlt : X < ((pre a b (k+1)).prod : ℝ)) :
    max ⌊X / ((pre a b k).prod : ℝ)⌋₊ ((pre a b k).getLastD 0) < digit a b k := by
  have hP : (0 : ℝ) < ((pre a b k).prod : ℝ) := by exact_mod_cast cnt_pre_prod_pos hba hk.le
  refine max_lt ?_ (cnt_getLastD_lt_digit hba hk)
  rw [Nat.floor_lt (div_nonneg hX hP.le), div_lt_iff₀ hP]
  rw [cnt_pre_prod_succ_real] at hlt
  linarith

lemma cnt_sort_prod_real (s : Finset ℕ) :
    (((s.sort (· ≤ ·)).prod : ℕ) : ℝ) = ∏ x ∈ s, (x : ℝ) := by
  rw [(Finset.sort_perm_toList s _).prod_eq, Finset.prod_toList]; push_cast; rfl

lemma cnt_sort_chain {s : Finset ℕ} {r : ℕ} (hr : 1 ≤ r) (hs : s ⊆ Finset.Ioo 0 r) :
    List.IsChain (· < ·) (0 :: s.sort (· ≤ ·)) ∧
      List.IsChain (· < ·) (0 :: (s.sort (· ≤ ·) ++ [r])) := by
  have hpw : (s.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort s).pairwise
  have hmem : ∀ x ∈ s.sort (· ≤ ·), 0 < x ∧ x < r := fun x hx => by
    have := hs ((Finset.mem_sort _).1 hx); simpa using this
  constructor
  · rw [List.isChain_iff_pairwise, List.pairwise_cons]
    exact ⟨fun x hx => (hmem x hx).1, hpw⟩
  · rw [List.isChain_iff_pairwise, List.pairwise_cons, List.pairwise_append]
    refine ⟨fun x hx => ?_, hpw, by simp, fun x hx y hy => ?_⟩
    · rcases List.mem_append.1 hx with h | h
      · exact (hmem x h).1
      · simp at h; omega
    · simp at hy; subst hy; exact (hmem x hx).2

lemma cnt_sort_mem_Str {s : Finset ℕ} {r : ℕ} {X : ℝ} (hr : 1 ≤ r)
    (hs : s ⊆ Finset.Ioo 0 r) (hX : (∏ x ∈ s, (x : ℝ)) * r ≤ X) :
    s.sort (· ≤ ·) ∈ Str X 0 1 (r + 1) := by
  apply mem_Str X _ 0 1 (r+1) le_rfl (cnt_sort_chain hr hs).1
  · rw [Finset.length_sort]
    have := Finset.card_le_card hs
    simp at this; omega
  · rw [cnt_sort_prod_real]
    have h0 : 0 ≤ ∏ x ∈ s, (x : ℝ) := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    push_cast; nlinarith


lemma cnt_mem_Icc_of_filter {a b : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h : b ∈ (Finset.Icc 1 a).filter P) : 1 ≤ b ∧ b ≤ a ∧ P b := by
  rw [Finset.mem_filter, Finset.mem_Icc] at h; exact ⟨h.1.1, h.1.2, h.2⟩

/-- Lemma 7, with `a μ(Q_d > X)` in first-crossing form. -/
theorem count_le (a d : ℕ) (X : ℝ) (hX : 1 ≤ X) :
    ((((Finset.Icc 1 a).filter fun b => len a b ≤ d).card : ℕ) : ℝ) ≤
      a * ∑ p ∈ Str X 0 1 d, wt X 0 1 p + 2 * ((Str X 0 1 (d + 1)).card : ℝ) := by
  classical
  set S := (Finset.Icc 1 a).filter fun b => len a b ≤ d with hS
  set A := S.filter fun b => ((pre a b (len a b)).prod : ℝ) ≤ X with hAdef
  let T : List ℕ → ℕ := fun p => max ⌊X / (p.prod : ℝ)⌋₊ (p.getLastD 0)
  let W : List ℕ → Finset ℕ := fun p => (Finset.Icc 1 a).filter fun b =>
    p.length < len a b ∧ pre a b p.length = p ∧ T p < digit a b p.length ∧
      digit a b p.length ≤ max (T p) a
  have hsub : S ⊆ A ∪ (Str X 0 1 d).biUnion W := by
    intro b hb
    obtain ⟨hb1, hba, hbd⟩ := cnt_mem_Icc_of_filter hb
    by_cases hsm : ((pre a b (len a b)).prod : ℝ) ≤ X
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hb, hsm⟩)
    · apply Finset.mem_union_right
      have hL := len_pos (a := a) hb1
      obtain ⟨k, hk, hle, hlt⟩ := cnt_first_cross (a := a) (b := b) (i := len a b - 1) hX
        (by rw [Nat.sub_add_cancel hL]; exact lt_of_not_ge hsm)
      have hkL : k < len a b := by omega
      rw [Finset.mem_biUnion]
      refine ⟨pre a b k, ?_, ?_⟩
      · apply mem_Str X _ 0 1 d le_rfl (pre_isChain hba hkL.le)
        · rw [pre_length]; omega
        · simpa using hle
      · rw [Finset.mem_filter, pre_length]
        have hT := cnt_max_lt_digit (by linarith) hba hkL hlt
        exact ⟨Finset.mem_Icc.2 ⟨hb1, hba⟩, hkL, rfl, hT,
          le_trans (digit_le hkL) (le_max_right _ _)⟩
  have hA : A.card ≤ (Str X 0 1 (d+1)).card := by
    apply Finset.card_le_card_of_injOn (fun b => pre a b (len a b))
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_filter] at hb
      obtain ⟨hb1, hba, hbd⟩ := cnt_mem_Icc_of_filter hb.1
      apply mem_Str X _ 0 1 (d+1) le_rfl (pre_isChain hba le_rfl)
      · rw [pre_length]; omega
      · simpa using hb.2
    · intro b hb b' hb' h
      rw [Finset.mem_coe, Finset.mem_filter] at hb hb'
      obtain ⟨hb1, hba, -⟩ := cnt_mem_Icc_of_filter hb.1
      obtain ⟨hb1', hba', -⟩ := cnt_mem_Icc_of_filter hb'.1
      exact eq_of_pre_len_eq hb1 hb1' hba hba' h
  have hW : ∀ p ∈ Str X 0 1 d, ((W p).card : ℝ) ≤ a * wt X 0 1 p + 1 := by
    intro p _
    have h := window_card_le a p (T p) (max (T p) a) (le_max_left _ _)
    refine le_trans h ?_
    have hU : (0:ℝ) ≤ 1 / (((max (T p) a : ℕ) : ℝ) + 1) := by positivity
    have hw : wt X 0 1 p = 1 / ((p.prod : ℝ) * ((T p : ℝ) + 1)) := by
      simp only [wt, T, Nat.cast_one, one_mul, Nat.cast_zero, zero_add]
    rw [hw]
    have ha : (0:ℝ) ≤ a / p.prod := by positivity
    have e : (a:ℝ) / p.prod * (1 / ((T p : ℝ) + 1)) =
        a * (1 / ((p.prod : ℝ) * ((T p : ℝ) + 1))) := by
      rw [div_mul_div_comm, mul_one, mul_one_div]
    rw [mul_sub]
    linarith [mul_nonneg ha hU]
  have h1 : S.card ≤ A.card + ∑ p ∈ Str X 0 1 d, (W p).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have h2 :
      ((S.card : ℕ) : ℝ) ≤ (A.card : ℝ) + ∑ p ∈ Str X 0 1 d, ((W p).card : ℝ) := by
    exact_mod_cast h1
  have h3 : ∑ p ∈ Str X 0 1 d, ((W p).card : ℝ) ≤
      ∑ p ∈ Str X 0 1 d, ((a:ℝ) * wt X 0 1 p + 1) :=
    Finset.sum_le_sum hW
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h3
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h3
  have h4 : ((Str X 0 1 d).card : ℝ) ≤ (Str X 0 1 (d+1)).card := by
    exact_mod_cast Finset.card_le_card (Str_mono X 0 1 d)
  have h5 : (A.card : ℝ) ≤ (Str X 0 1 (d+1)).card := by exact_mod_cast hA
  linarith


lemma cnt_short_card_le (X : ℝ) (r : ℕ) (hr : 1 ≤ r) :
    ((Finset.Ioo 0 r).powerset.filter
        (fun s : Finset ℕ => ¬ X < (∏ x ∈ s, (x : ℝ)) * r)).card ≤
      (Str X 0 1 (r+1)).card := by
  apply Finset.card_le_card_of_injOn (fun s => s.sort (· ≤ ·))
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hs
    exact cnt_sort_mem_Str hr hs.1 (not_lt.1 hs.2)
  · intro s _ t _ h
    have := congrArg List.toFinset h
    simpa [Finset.sort_toFinset] using this

lemma cnt_pre_eq_append {a b r : ℕ} {l : List ℕ} (h : pre a b (l.length + 1) = l ++ [r]) :
    pre a b l.length = l ∧ digit a b l.length = r := by
  rw [pre_succ] at h
  have := List.append_inj' h (by simp)
  exact ⟨this.1, by simpa using this.2⟩

theorem occ_le (a r : ℕ) (X : ℝ) (hX : 1 ≤ X) (hr : 1 ≤ r) :
    (occ a r : ℝ) ≤
      a / ((r : ℝ) + 1) + a * ∑ p ∈ Str X 0 1 (r + 1), wtR X r 0 1 p +
        2 * ((Str X 0 1 (r + 1)).card : ℝ) := by
  classical
  set O := (Finset.Icc 1 a).filter fun b => ∃ i < len a b, digit a b i = r with hO
  have hocc : occ a r = O.card := rfl
  set SH := (Finset.Ioo 0 r).powerset.filter
    (fun s : Finset ℕ => ¬ X < (∏ x ∈ s, (x : ℝ)) * r) with hSH
  let Ws : Finset ℕ → Finset ℕ := fun s => (Finset.Icc 1 a).filter fun b =>
    (s.sort (· ≤ ·)).length < len a b ∧
      pre a b (s.sort (· ≤ ·)).length = s.sort (· ≤ ·) ∧
      r - 1 < digit a b (s.sort (· ≤ ·)).length ∧ digit a b (s.sort (· ≤ ·)).length ≤ r
  let T : List ℕ → ℕ := fun p => min (max ⌊X / (p.prod : ℝ)⌋₊ (p.getLastD 0)) r
  let Wl : List ℕ → Finset ℕ := fun p => (Finset.Icc 1 a).filter fun b =>
    p.length < len a b ∧ pre a b p.length = p ∧ T p < digit a b p.length ∧
      digit a b p.length ≤ r
  have hsub : O ⊆ SH.biUnion Ws ∪ (Str X 0 1 (r+1)).biUnion Wl := by
    intro b hb
    obtain ⟨hb1, hba, i, hi, hdi⟩ := cnt_mem_Icc_of_filter hb
    have hchain := pre_isChain hba hi.le
    by_cases hsm : X < ((pre a b (i+1)).prod : ℝ)
    · apply Finset.mem_union_right
      obtain ⟨k, hk, hle, hlt⟩ := cnt_first_cross hX hsm
      have hkL : k < len a b := by omega
      have hir := cnt_succ_le_digit hba hi
      rw [Finset.mem_biUnion]
      refine ⟨pre a b k, ?_, ?_⟩
      · apply mem_Str X _ 0 1 (r+1) le_rfl (pre_isChain hba hkL.le)
        · rw [pre_length]; omega
        · simpa using hle
      · rw [Finset.mem_filter, pre_length]
        have hT := cnt_max_lt_digit (by linarith) hba hkL hlt
        have hdk : digit a b k ≤ r := by
          rcases hk.lt_or_eq with h | h
          · exact hdi ▸ (digit_strictMonoOn h hi).le
          · rw [h, hdi]
        exact ⟨Finset.mem_Icc.2 ⟨hb1, hba⟩, hkL, rfl, lt_of_le_of_lt (min_le_left _ _) hT,
          hdk⟩
    · apply Finset.mem_union_left
      have hpw : (pre a b i).Pairwise (· < ·) :=
        (List.pairwise_cons.1 (List.isChain_iff_pairwise.1 hchain)).2
      have hsort : (pre a b i).toFinset.sort (· ≤ ·) = pre a b i :=
        (List.toFinset_sort _ hpw.nodup).2 (hpw.imp le_of_lt)
      rw [Finset.mem_biUnion]
      refine ⟨(pre a b i).toFinset, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, ?_⟩
        · intro x hx
          rw [List.mem_toFinset, cnt_mem_pre] at hx
          obtain ⟨j, hj, rfl⟩ := hx
          rw [Finset.mem_Ioo]
          exact ⟨digit_pos hba (by omega), hdi ▸ digit_strictMonoOn hj hi⟩
        · rw [← cnt_sort_prod_real, hsort, ← hdi, ← cnt_pre_prod_succ_real]; exact hsm
      · rw [Finset.mem_filter, hsort, pre_length]
        exact ⟨Finset.mem_Icc.2 ⟨hb1, hba⟩, hi, rfl, by omega, hdi.le⟩
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  have hWs : ∀ s ∈ SH, ((Ws s).card : ℝ) ≤
      a * (1 / ((∏ x ∈ s, (x : ℝ)) * r * (r + 1))) + 1 := by
    intro s _
    have h := window_card_le a (s.sort (· ≤ ·)) (r - 1) r (Nat.sub_le r 1)
    refine le_trans h ?_
    rw [cnt_sort_prod_real]
    have hc : ((r - 1 : ℕ) : ℝ) + 1 = r := by rw [Nat.cast_sub hr]; simp
    rw [hc]
    have e1 : 1 / (r : ℝ) - 1 / ((r : ℝ) + 1) = 1 / ((r : ℝ) * (r + 1)) := by
      field_simp; ring
    rw [e1, div_mul_div_comm, mul_one, mul_one_div, mul_assoc]
  have hWl : ∀ p ∈ Str X 0 1 (r+1), ((Wl p).card : ℝ) ≤ a * wtR X r 0 1 p + 1 := by
    intro p _
    have h := window_card_le a p (T p) r (min_le_right _ _)
    refine le_trans h ?_
    have hw :
        wtR X r 0 1 p = 1 / (p.prod : ℝ) * (1 / ((T p : ℝ) + 1) - 1 / ((r : ℝ) + 1)) := by
      simp only [wtR, T, Nat.cast_one, one_mul, Nat.cast_zero, zero_add]
    rw [hw]; apply le_of_eq; ring
  have h1 : O.card ≤ ∑ s ∈ SH, (Ws s).card + ∑ p ∈ Str X 0 1 (r+1), (Wl p).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
  have h2 : ((O.card : ℕ) : ℝ) ≤ ∑ s ∈ SH, ((Ws s).card : ℝ) +
      ∑ p ∈ Str X 0 1 (r+1), ((Wl p).card : ℝ) := by
    exact_mod_cast h1
  have h3 := Finset.sum_le_sum hWs
  have h4 := Finset.sum_le_sum hWl
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h3 h4
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h3 h4
  have h5 : ∑ s ∈ SH, 1 / ((∏ x ∈ s, (x : ℝ)) * r * (r + 1)) ≤ 1 / ((r : ℝ) + 1) := by
    rw [← total_sum_eq r hr]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro s _ _
    have : 0 ≤ ∏ x ∈ s, (x : ℝ) := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
    positivity
  have h6 : (SH.card : ℝ) ≤ (Str X 0 1 (r+1)).card := by exact_mod_cast cnt_short_card_le X r hr
  have ha : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have h7 := mul_le_mul_of_nonneg_left h5 ha
  rw [mul_one_div] at h7
  rw [hocc]
  linarith

theorem occ_ge (a r : ℕ) (X t : ℝ) (hX : 1 ≤ X) (ht : 0 ≤ t) (hr : 1 ≤ r) :
    a / ((r : ℝ) + 1) - a * (X ^ (-t) * E t r 0) - ((Str X 0 1 (r + 1)).card : ℝ) ≤
      (occ a r : ℝ) := by
  classical
  set O := (Finset.Icc 1 a).filter fun b => ∃ i < len a b, digit a b i = r with hO
  have hocc : occ a r = O.card := rfl
  set SH := (Finset.Ioo 0 r).powerset.filter
    (fun s : Finset ℕ => ¬ X < (∏ x ∈ s, (x : ℝ)) * r) with hSH
  let C : Finset ℕ → Finset ℕ := fun s => (Finset.Icc 1 a).filter fun b =>
    (s.sort (· ≤ ·) ++ [r]).length ≤ len a b ∧
      pre a b (s.sort (· ≤ ·) ++ [r]).length = s.sort (· ≤ ·) ++ [r]
  have hC : ∀ s b, b ∈ C s → 1 ≤ b ∧ b ≤ a ∧ (s.sort (· ≤ ·)).length < len a b ∧
      pre a b (s.sort (· ≤ ·)).length = s.sort (· ≤ ·) ∧
      digit a b (s.sort (· ≤ ·)).length = r := by
    intro s b hb
    obtain ⟨hb1, hba, hlen, hpre⟩ := cnt_mem_Icc_of_filter hb
    rw [List.length_append, List.length_singleton] at hlen hpre
    exact ⟨hb1, hba, hlen, cnt_pre_eq_append hpre⟩
  have hsub : SH.biUnion C ⊆ O := by
    intro b hb
    rw [Finset.mem_biUnion] at hb
    obtain ⟨s, _, hbC⟩ := hb
    obtain ⟨hb1, hba, hlen, -, hd⟩ := hC s b hbC
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hb1, hba⟩, _, hlen, hd⟩
  have hdisj : (SH : Set (Finset ℕ)).PairwiseDisjoint C := by
    intro s _ s' _ hss'
    rw [Function.onFun, Finset.disjoint_left]
    intro b hb hb'
    obtain ⟨-, -, hl, hp, hd⟩ := hC s b hb
    obtain ⟨-, -, hl', hp', hd'⟩ := hC s' b hb'
    apply hss'
    rcases lt_trichotomy (s.sort (· ≤ ·)).length (s'.sort (· ≤ ·)).length with h | h | h
    · have := digit_strictMonoOn h hl'; omega
    · rw [h] at hp
      have e := hp.symm.trans hp'
      have := congrArg List.toFinset e
      simpa [Finset.sort_toFinset] using this
    · have := digit_strictMonoOn h hl; omega
  have hcard : ∀ s ∈ SH, (a : ℝ) * (1 / ((∏ x ∈ s, (x : ℝ)) * r * (r + 1))) - 1 ≤
      ((C s).card : ℝ) := by
    intro s hs
    rw [Finset.mem_filter, Finset.mem_powerset] at hs
    have h := cyl_card_ge a (s.sort (· ≤ ·) ++ [r]) (cnt_sort_chain hr hs.1).2 (by simp)
    refine le_trans (le_of_eq ?_) h
    rw [List.getLast_append_singleton, List.prod_append, List.prod_singleton, Nat.cast_mul,
      cnt_sort_prod_real, mul_one_div]
  have h1 : (O.card : ℝ) ≥ ∑ s ∈ SH, ((C s).card : ℝ) := by
    have := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at this
    exact_mod_cast this
  have h3 := Finset.sum_le_sum hcard
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h3
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h3
  have h5 : 1 / ((r : ℝ) + 1) - X ^ (-t) * E t r 0 ≤
      ∑ s ∈ SH, 1 / ((∏ x ∈ s, (x : ℝ)) * r * (r + 1)) := by
    rw [← total_sum_eq r hr, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioo 0 r).powerset
      (fun q : Finset ℕ => X < (∏ x ∈ q, (x : ℝ)) * r)]
    have := long_sum_le X t (by linarith) ht r hr
    linarith
  have h6 : (SH.card : ℝ) ≤ (Str X 0 1 (r+1)).card := by exact_mod_cast cnt_short_card_le X r hr
  have ha : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have h7 := mul_le_mul_of_nonneg_left h5 ha
  rw [mul_sub, mul_one_div] at h7
  rw [hocc]
  linarith

end PierceLengthMean
