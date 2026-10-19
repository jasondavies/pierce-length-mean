module

public import PierceLengthMean.Strings

@[expose] public section

/-!
# Weighted sums over digit strings with digits capped at `r` (paper, Proposition 10)
-/

namespace PierceLengthMean

/-- First-crossing weight with digits capped at `r`. -/
noncomputable def wtR (X : ℝ) (r j P : ℕ) (p : List ℕ) : ℝ :=
  ((j : ℝ) + 1) / (p.prod : ℝ) *
    (1 / (((min (max ⌊X / ((P : ℝ) * p.prod)⌋₊ (p.getLastD j)) r : ℕ) : ℝ) + 1) -
      1 / ((r : ℝ) + 1))

/-- `E t r j = ∏_{j < k ≤ r} (k + k^t)/(k + 1)`, the moment
`𝔼[∏_{digits k ∈ (j, r]} k^t]`. -/
noncomputable def E (t : ℝ) (r j : ℕ) : ℝ :=
  ∏ k ∈ Finset.Ioc j r, (((k : ℝ) + (k : ℝ) ^ t) / ((k : ℝ) + 1))

/-! ## Auxiliary lemmas -/

lemma E_nonneg_one_le (t : ℝ) (ht : 0 ≤ t) (r j : ℕ) : 1 ≤ E t r j := by
  unfold E
  apply Finset.one_le_prod₀
  intro k hk
  simp at hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have : (1 : ℝ) ≤ (k : ℝ) ^ t := Real.one_le_rpow hk1 ht
  rw [le_div_iff₀ (by positivity)]; linarith

lemma telescope (u : ℕ) : ∀ r, u ≤ r →
    ∑ m ∈ Finset.Ioc u r, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) =
      1 / ((u : ℝ) + 1) - 1 / ((r : ℝ) + 1) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    rw [Finset.sum_Ioc_succ_top hr, ih]; push_cast; field_simp; ring

lemma telescope_min (u r : ℕ) :
    ∑ m ∈ Finset.Ioc u r, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) =
      1 / (((min u r : ℕ) : ℝ) + 1) - 1 / ((r : ℝ) + 1) := by
  rcases le_total u r with h | h
  · rw [telescope u r h, min_eq_left h]
  · rw [min_eq_right h, Finset.Ioc_eq_empty (by omega)]; simp

lemma E_succ (t : ℝ) (r j : ℕ) (h : j < r) :
    E t r j = ((((j + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) ^ t) / (((j + 1 : ℕ) : ℝ) + 1)) *
      E t r (j + 1) := by
  unfold E
  have : Finset.Ioc j r = insert (j + 1) (Finset.Ioc (j + 1) r) := by
    ext x; simp; omega
  rw [this, Finset.prod_insert (by simp)]

lemma E_rec (t : ℝ) (r : ℕ) : ∀ d j, j + d = r →
    E t r j = ∑ m ∈ Finset.Ioc j r,
      ((j : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) + 1)) * (m : ℝ) ^ t * E t r m +
        ((j : ℝ) + 1) / ((r : ℝ) + 1) := by
  intro d
  induction d with
  | zero =>
    intro j hj
    subst hj
    simp [E]
    rw [div_self (by positivity)]
  | succ d ih =>
    intro j hj
    have hjr : j < r := by omega
    have hins : Finset.Ioc j r = insert (j + 1) (Finset.Ioc (j + 1) r) := by
      ext x; simp; omega
    rw [hins, Finset.sum_insert (by simp), E_succ t r j hjr, ih (j + 1) (by omega)]
    have key : ∑ m ∈ Finset.Ioc (j + 1) r,
        ((j : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) + 1)) * (m : ℝ) ^ t * E t r m =
        ((j : ℝ) + 1) / ((j : ℝ) + 2) * ∑ m ∈ Finset.Ioc (j + 1) r,
        (((j + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) + 1)) * (m : ℝ) ^ t * E t r m := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; push_cast
      field_simp; ring
    rw [key]
    push_cast
    field_simp
    ring


lemma Str_succ' (X : ℝ) (j P n : ℕ) : Str X j P (n + 1) =
    insert [] ((Finset.Ioc j ⌊X / (P : ℝ)⌋₊).biUnion fun m =>
      (Str X m (P * m) n).image (m :: ·)) := by
  rw [Str]

lemma le_getLastD_of_mem_Str (X : ℝ) :
    ∀ (n j P : ℕ) (p : List ℕ), p ∈ Str X j P n → j ≤ p.getLastD j := by
  intro n
  induction n with
  | zero => intro j P p hp; simp [Str] at hp
  | succ n ih =>
    intro j P p hp
    rw [Str_succ'] at hp
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ioc] at hp
    rcases hp with rfl | ⟨m, ⟨hjm, _⟩, a, ha, rfl⟩
    · simp
    · rw [List.getLastD_cons]
      have := ih m (P * m) a ha
      omega

lemma wtR_nonneg (X : ℝ) (r j P : ℕ) (p : List ℕ) : 0 ≤ wtR X r j P p := by
  unfold wtR
  apply mul_nonneg (by positivity)
  rw [sub_nonneg]
  apply one_div_le_one_div_of_le (by positivity)
  have : (min (max ⌊X / ((P : ℝ) * p.prod)⌋₊ (p.getLastD j)) r) ≤ r := min_le_right _ _
  have : ((min (max ⌊X / ((P : ℝ) * p.prod)⌋₊ (p.getLastD j)) r : ℕ) : ℝ) ≤ r := by
    exact_mod_cast this
  linarith

lemma wtR_eq_zero (X : ℝ) (r j P : ℕ) (p : List ℕ) (h : r ≤ p.getLastD j) :
    wtR X r j P p = 0 := by
  unfold wtR
  rw [min_eq_right (le_trans h (le_max_right _ _))]
  simp

lemma sum_wtR_eq_zero (X : ℝ) (r j P n : ℕ) (h : r ≤ j) :
    ∑ p ∈ Str X j P n, wtR X r j P p = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  exact wtR_eq_zero X r j P p (le_trans h (le_getLastD_of_mem_Str X n j P p hp))

lemma wtR_cons (X : ℝ) (r j P m : ℕ) (p : List ℕ) :
    wtR X r j P (m :: p) =
      ((j : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) + 1)) * wtR X r m (P * m) p := by
  unfold wtR
  simp only [List.prod_cons, List.getLastD_cons, Nat.cast_mul]
  rw [show (P : ℝ) * ((m : ℝ) * (p.prod : ℝ)) = (P : ℝ) * m * p.prod by ring]
  rw [← mul_assoc]
  congr 1
  rcases eq_or_ne (m : ℝ) 0 with hm | hm
  · simp [hm]
  rcases eq_or_ne (p.prod : ℝ) 0 with hp | hp
  · simp [hp]
  field_simp

theorem sum_wtR_le' (X t : ℝ) (hX : 0 < X) (ht : 0 ≤ t) (r : ℕ) :
    ∀ (n j P : ℕ), 1 ≤ P →
      ∑ p ∈ Str X j P n, wtR X r j P p ≤ ((P : ℝ) / X) ^ t * E t r j := by
  have hE : ∀ j, 0 ≤ E t r j := fun j => le_trans zero_le_one (E_nonneg_one_le t ht r j)
  intro n
  induction n with
  | zero => intro j P hP; simp [Str]; exact mul_nonneg (by positivity) (hE j)
  | succ n ih =>
    intro j P hP
    rcases le_or_gt r j with hrj | hjr
    · rw [sum_wtR_eq_zero X r j P _ hrj]; exact mul_nonneg (by positivity) (hE j)
    set T := ⌊X / (P : ℝ)⌋₊ with hT
    have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
    set B : ℕ → ℝ := fun m => ((P : ℝ) / X) ^ t *
      (((j : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) + 1)) * (m : ℝ) ^ t * E t r m) with hB
    have hBnn : ∀ m, 0 ≤ B m := fun m => by
      simp only [hB]; exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hE m))
    -- children
    have hchild : ∑ x ∈ (Finset.Ioc j T).biUnion (fun m => (Str X m (P * m) n).image (m :: ·)),
        wtR X r j P x ≤ ∑ m ∈ (Finset.Ioc j r).filter (· ≤ T), B m := by
      rw [Finset.sum_biUnion]
      · have hset : (Finset.Ioc j r).filter (· ≤ T) = (Finset.Ioc j T).filter (· ≤ r) := by
          ext x; simp; omega
        rw [hset, Finset.sum_filter]
        apply Finset.sum_le_sum
        intro m hm
        rw [Finset.mem_Ioc] at hm
        rw [Finset.sum_image (fun a _ b _ h => List.cons_injective h)]
        simp_rw [wtR_cons]
        rw [← Finset.mul_sum]
        split_ifs with hmr
        · have hm1 : 1 ≤ P * m :=
            Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
          have := ih m (P * m) hm1
          calc ((j : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) + 1)) *
                ∑ i ∈ Str X m (P * m) n, wtR X r m (P * m) i
              ≤ ((j : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) + 1)) *
                ((((P * m : ℕ) : ℝ) / X) ^ t * E t r m) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = B m := by
                simp only [hB]
                rw [Nat.cast_mul, mul_div_right_comm, Real.mul_rpow (by positivity) (by positivity)]
                ring
        · rw [sum_wtR_eq_zero X r m (P * m) n (by omega)]; simp
      · intro a _ b _ hab
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hxa hxb
        simp only [Finset.mem_image] at hxa hxb
        obtain ⟨u, _, rfl⟩ := hxa
        obtain ⟨v, _, hv⟩ := hxb
        exact hab (List.cons.inj hv).1.symm
    have hroot :
        wtR X r j P [] ≤ ∑ m ∈ (Finset.Ioc j r).filter (fun m => ¬ m ≤ T), B m := by
      have hset : (Finset.Ioc j r).filter (fun m => ¬ m ≤ T) = Finset.Ioc (max T j) r := by
        ext x; simp; omega
      rw [hset]
      have h1 : wtR X r j P [] = ∑ m ∈ Finset.Ioc (max T j) r,
          ((j : ℝ) + 1) * (1 / ((m : ℝ) * ((m : ℝ) + 1))) := by
        rw [← Finset.mul_sum, telescope_min]
        simp [wtR, hT]
      rw [h1]
      apply Finset.sum_le_sum
      intro m hm
      rw [Finset.mem_Ioc] at hm
      have hTm : T < m := by omega
      have hXm : X < (P : ℝ) * m := by
        have h := Nat.lt_floor_add_one (X / (P : ℝ))
        rw [← hT] at h
        have : (T : ℝ) + 1 ≤ m := by exact_mod_cast hTm
        rw [div_lt_iff₀ hP0] at h
        nlinarith
      have hge : 1 ≤ ((P : ℝ) / X) ^ t * (m : ℝ) ^ t := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        apply Real.one_le_rpow _ ht
        rw [div_mul_eq_mul_div, le_div_iff₀ hX]; linarith
      have hE1 := E_nonneg_one_le t ht r m
      simp only [hB]
      have hc : (0 : ℝ) ≤ ((j : ℝ) + 1) * (1 / ((m : ℝ) * ((m : ℝ) + 1))) := by positivity
      calc ((j : ℝ) + 1) * (1 / ((m : ℝ) * ((m : ℝ) + 1)))
          ≤ ((j : ℝ) + 1) * (1 / ((m : ℝ) * ((m : ℝ) + 1))) *
              (((P : ℝ) / X) ^ t * (m : ℝ) ^ t * E t r m) := by
            apply le_mul_of_one_le_right hc
            nlinarith
        _ = _ := by ring
    rw [Str_succ', Finset.sum_insert (by simp)]
    have htot : ∑ m ∈ Finset.Ioc j r, B m ≤ ((P : ℝ) / X) ^ t * E t r j := by
      simp only [hB]
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [E_rec t r (r - j) j (by omega)]
      have : (0 : ℝ) ≤ ((j : ℝ) + 1) / ((r : ℝ) + 1) := by positivity
      linarith
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc j r) (· ≤ T)] at htot
    linarith


lemma E_zero_succ (t : ℝ) (r : ℕ) :
    E t (r + 1) 0 = E t r 0 *
      ((((r + 1 : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) ^ t) / (((r + 1 : ℕ) : ℝ) + 1)) := by
  unfold E
  rw [Finset.prod_Ioc_succ_top (Nat.zero_le r)]

lemma step_ineq (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (k : ℝ) (hk : 1 ≤ k) :
    (k + k ^ t) / k ≤ Real.exp ((k ^ t - (k - 1) ^ t) / t) := by
  have hk0 : 0 < k := by linarith
  have hb := rpow_one_add_le_one_add_mul_self (s := -1 / k)
    (by rw [neg_div, neg_le_neg_iff, div_le_one hk0]; exact hk) ht0.le ht1
  have hsplit : (k - 1) ^ t = k ^ t * (1 + -1 / k) ^ t := by
    rw [← Real.mul_rpow hk0.le
      (by rw [neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_one hk0]; exact hk)]
    congr 1; field_simp; ring
  have hkt : 0 < k ^ t := Real.rpow_pos_of_pos hk0 t
  have h1 : t * (k ^ t / k) ≤ k ^ t - (k - 1) ^ t := by
    rw [hsplit]
    have := mul_le_mul_of_nonneg_left hb hkt.le
    have e : k ^ t * (1 + t * (-1 / k)) = k ^ t - t * (k ^ t / k) := by ring
    linarith
  have h2 : k ^ t / k ≤ (k ^ t - (k - 1) ^ t) / t := by
    rw [le_div_iff₀ ht0]; linarith
  calc (k + k ^ t) / k = k ^ t / k + 1 := by field_simp; ring
    _ ≤ (k ^ t - (k - 1) ^ t) / t + 1 := by linarith
    _ ≤ _ := Real.add_one_le_exp _

lemma E_le_aux (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (r : ℕ) (hr : 1 ≤ r) :
    E t r 0 ≤ 2 / ((r : ℝ) + 1) * Real.exp (((r : ℝ) ^ t - 1) / t) := by
  induction r, hr using Nat.le_induction with
  | base => simp [E]; norm_num
  | succ r hr ih =>
    rw [E_zero_succ]
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    set k : ℝ := ((r + 1 : ℕ) : ℝ) with hk
    have hkr : k = (r : ℝ) + 1 := by rw [hk]; push_cast; ring
    have hk1 : 1 ≤ k := by rw [hkr]; linarith
    have hs := step_ineq t ht0 ht1 k hk1
    have hkm : k - 1 = r := by rw [hkr]; ring
    rw [hkm] at hs
    have hf0 : 0 ≤ (k + k ^ t) / (k + 1) := by positivity
    calc E t r 0 * ((k + k ^ t) / (k + 1))
        ≤ 2 / ((r : ℝ) + 1) * Real.exp (((r : ℝ) ^ t - 1) / t) * ((k + k ^ t) / (k + 1)) :=
          mul_le_mul_of_nonneg_right ih hf0
      _ = 2 / (k + 1) * Real.exp (((r : ℝ) ^ t - 1) / t) * ((k + k ^ t) / k) := by
          rw [hkr]; field_simp
      _ ≤ 2 / (k + 1) * Real.exp (((r : ℝ) ^ t - 1) / t) *
            Real.exp ((k ^ t - (r : ℝ) ^ t) / t) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 2 / (k + 1) * Real.exp ((k ^ t - 1) / t) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring

theorem E_le' (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (r : ℕ) (hr : 1 ≤ r) :
    E t r 0 ≤ Real.exp (((r : ℝ) ^ t - 1) / t - Real.log ((r : ℝ) + 1) + Real.log 2) := by
  rw [Real.exp_add, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by norm_num)]
  have := E_le_aux t ht0 ht1 r hr
  calc E t r 0 ≤ 2 / ((r : ℝ) + 1) * Real.exp (((r : ℝ) ^ t - 1) / t) := this
    _ = _ := by field_simp


lemma E_zero_mul (t : ℝ) (r : ℕ) :
    E t r 0 * ((r : ℝ) + 1) = ∏ k ∈ Finset.Ioc 0 r, (1 + (k : ℝ) ^ t / (k : ℝ)) := by
  induction r with
  | zero => simp [E]
  | succ r ih =>
    rw [E_zero_succ, Finset.prod_Ioc_succ_top (Nat.zero_le r), ← ih]
    have : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    push_cast at this ⊢
    field_simp

lemma prod_Ioc_one_add_inv (r : ℕ) :
    ∏ k ∈ Finset.Ioc 0 r, (1 + 1 / (k : ℝ)) = (r : ℝ) + 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_Ioc_succ_top (Nat.zero_le r), ih]
    push_cast; field_simp

theorem total_sum_eq' (r : ℕ) (hr : 1 ≤ r) :
    ∑ q ∈ (Finset.Ioo (0 : ℕ) r).powerset, 1 / ((∏ x ∈ q, (x : ℝ)) * r * (r + 1)) =
      1 / ((r : ℝ) + 1) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : ∀ q : Finset ℕ, 1 / ((∏ x ∈ q, (x : ℝ)) * r * (r + 1)) =
      1 / ((r : ℝ) * (r + 1)) * ∏ x ∈ q, (1 / (x : ℝ)) := by
    intro q
    rw [Finset.prod_div_distrib, Finset.prod_const_one, div_mul_div_comm, one_mul,
      mul_comm ((r : ℝ) * (r + 1)), mul_assoc]
  simp_rw [h1]
  rw [← Finset.mul_sum, ← Finset.prod_one_add]
  have h2 := prod_Ioc_one_add_inv r
  rw [← Finset.Ioo_insert_right (by omega : 0 < r), Finset.prod_insert (by simp)] at h2
  have h3 : ∏ x ∈ Finset.Ioo 0 r, (1 + 1 / (x : ℝ)) = r := by
    field_simp at h2
    exact h2
  rw [h3]; field_simp

theorem long_sum_le' (X t : ℝ) (hX : 0 < X) (ht : 0 ≤ t) (r : ℕ) (hr : 1 ≤ r) :
    ∑ q ∈ (Finset.Ioo (0 : ℕ) r).powerset.filter
          (fun q : Finset ℕ => X < (∏ x ∈ q, (x : ℝ)) * r),
        1 / ((∏ x ∈ q, (x : ℝ)) * r * (r + 1)) ≤ X ^ (-t) * E t r 0 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  set f : ℕ → ℝ := fun x => (x : ℝ) ^ t / (x : ℝ) with hf
  have hfnn : ∀ x, 0 ≤ f x := fun x => by simp only [hf]; positivity
  set c : ℝ := X ^ (-t) * ((r : ℝ) ^ t / r / (r + 1)) with hc
  have hcnn : 0 ≤ c := by simp only [hc]; positivity
  have hterm : ∀ q ∈ (Finset.Ioo (0 : ℕ) r).powerset.filter
      (fun q : Finset ℕ => X < (∏ x ∈ q, (x : ℝ)) * r),
      1 / ((∏ x ∈ q, (x : ℝ)) * r * (r + 1)) ≤ c * ∏ x ∈ q, f x := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_powerset] at hq
    obtain ⟨hsub, hXq⟩ := hq
    set Q := ∏ x ∈ q, (x : ℝ) with hQ
    have hQ0 : 0 < Q := by
      apply Finset.prod_pos
      intro x hx
      have := hsub hx
      rw [Finset.mem_Ioo] at this
      exact_mod_cast this.1
    have hpf : ∏ x ∈ q, f x = Q ^ t / Q := by
      simp only [hf]
      rw [Finset.prod_div_distrib, Real.finsetProd_rpow _ _ (fun i _ => by positivity)]
    rw [hpf]
    have h1 : 1 ≤ (Q * r) ^ t / X ^ t := by
      rw [← Real.div_rpow (by positivity) hX.le]
      apply Real.one_le_rpow _ ht
      rw [le_div_iff₀ hX]; linarith
    have hXt : 0 < X ^ t := Real.rpow_pos_of_pos hX t
    have heq : c * (Q ^ t / Q) = ((Q * r) ^ t / X ^ t) * (1 / (Q * r * (r + 1))) := by
      simp only [hc]
      rw [Real.rpow_neg hX.le, Real.mul_rpow hQ0.le hr0.le]
      field_simp
    rw [heq]
    exact le_mul_of_one_le_left (by positivity) h1
  calc _ ≤ ∑ q ∈ (Finset.Ioo (0 : ℕ) r).powerset.filter
          (fun q : Finset ℕ => X < (∏ x ∈ q, (x : ℝ)) * r), c * ∏ x ∈ q, f x :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ q ∈ (Finset.Ioo (0 : ℕ) r).powerset, c * ∏ x ∈ q, f x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun q _ _ => mul_nonneg hcnn (Finset.prod_nonneg fun x _ => hfnn x))
    _ = c * ∏ x ∈ Finset.Ioo 0 r, (1 + f x) := by rw [← Finset.mul_sum, Finset.prod_one_add]
    _ ≤ X ^ (-t) * E t r 0 := by
        have hE := E_zero_mul t r
        rw [← Finset.Ioo_insert_right (by omega : 0 < r), Finset.prod_insert (by simp)] at hE
        have hE' : E t r 0 * ((r : ℝ) + 1) = (1 + f r) * ∏ x ∈ Finset.Ioo 0 r, (1 + f x) := hE
        have hEeq :
            E t r 0 = (1 + f r) * (∏ x ∈ Finset.Ioo 0 r, (1 + f x)) / ((r : ℝ) + 1) := by
          rw [eq_div_iff (by positivity), hE']
        rw [hEeq]
        have hP : 0 ≤ ∏ x ∈ Finset.Ioo 0 r, (1 + f x) :=
          Finset.prod_nonneg fun x _ => by linarith [hfnn x]
        have hXt : 0 ≤ X ^ (-t) := by positivity
        simp only [hc]
        rw [show X ^ (-t) * ((1 + f r) * (∏ x ∈ Finset.Ioo 0 r, (1 + f x)) / ((r : ℝ) + 1)) =
            X ^ (-t) * (1 + f r) / ((r : ℝ) + 1) * ∏ x ∈ Finset.Ioo 0 r, (1 + f x) by ring]
        rw [show X ^ (-t) * ((r : ℝ) ^ t / r / (r + 1)) * ∏ x ∈ Finset.Ioo 0 r, (1 + f x) =
            X ^ (-t) * f r / ((r : ℝ) + 1) * ∏ x ∈ Finset.Ioo 0 r, (1 + f x) by
              simp only [hf]; ring]
        apply mul_le_mul_of_nonneg_right _ hP
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hXt
        linarith

theorem sum_wtR_le (X t : ℝ) (hX : 0 < X) (ht : 0 ≤ t) (r : ℕ) :
    ∀ (n j P : ℕ), 1 ≤ P →
      ∑ p ∈ Str X j P n, wtR X r j P p ≤ ((P : ℝ) / X) ^ t * E t r j := by
  exact sum_wtR_le' X t hX ht r

theorem E_le (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (r : ℕ) (hr : 1 ≤ r) :
    E t r 0 ≤ Real.exp (((r : ℝ) ^ t - 1) / t - Real.log ((r : ℝ) + 1) + Real.log 2) := by
  exact E_le' t ht0 ht1 r hr

/-- The cylinders `C(q, r)` with `∏ q · r > X` have total measure at most `X^{-t} E`. -/
theorem long_sum_le (X t : ℝ) (hX : 0 < X) (ht : 0 ≤ t) (r : ℕ) (hr : 1 ≤ r) :
    ∑ q ∈ (Finset.Ioo (0 : ℕ) r).powerset.filter
          (fun q : Finset ℕ => X < (∏ x ∈ q, (x : ℝ)) * r),
        1 / ((∏ x ∈ q, (x : ℝ)) * r * (r + 1)) ≤ X ^ (-t) * E t r 0 := by
  exact long_sum_le' X t hX ht r hr

/-- The cylinders `C(q, r)` have total measure `1 / (r + 1)`. -/
theorem total_sum_eq (r : ℕ) (hr : 1 ≤ r) :
    ∑ q ∈ (Finset.Ioo (0 : ℕ) r).powerset, 1 / ((∏ x ∈ q, (x : ℝ)) * r * (r + 1)) =
      1 / ((r : ℝ) + 1) := by
  exact total_sum_eq' r hr

end PierceLengthMean
