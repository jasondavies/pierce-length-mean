module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Totient
public import PierceLengthMean.Count

/-! # Main results (paper, Theorem 1 and Corollary 2) -/

@[expose] public section

open Real Filter

namespace PierceLengthMean

/-- Polynomials are eventually dominated by exponentials. -/
lemma poly_le_exp {A B C η : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hη : 0 < η) :
    ∀ᶠ s : ℝ in atTop, A * s ^ 2 + B * s + C ≤ exp (η * s) := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (6 * (A + B + C) / η ^ 3)]
    with s h1 h2
  have hηs : 0 ≤ η * s := by positivity
  have he := Real.pow_div_factorial_le_exp (η * s) hηs 3
  have h3 : (6 * (A + B + C)) ≤ s * η ^ 3 := by
    rwa [div_le_iff₀ (by positivity)] at h2
  have hfac : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac] at he
  have hs2 : s ≤ s ^ 2 := by nlinarith
  have hs1 : 1 ≤ s ^ 2 := by nlinarith
  have key : A * s ^ 2 + B * s + C ≤ (A + B + C) * s ^ 2 := by nlinarith
  have key2 : (A + B + C) * s ^ 2 ≤ (η * s) ^ 3 / 6 := by
    have : 0 ≤ s ^ 2 := by positivity
    nlinarith
  linarith

/-- `√(log a) → ∞`. -/
lemma tendsto_sqrt_log : Tendsto (fun a : ℕ => √(log a)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma sum_len_ge (a : ℕ) (T : Finset ℕ) (t : ℝ) :
    t * T.card - t * ((T.filter fun b => (len a b : ℝ) ≤ t).card : ℝ) ≤
      ∑ b ∈ T, (len a b : ℝ) := by
  rw [Finset.card_filter, Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro b _
  split_ifs with h
  · simp
  · push Not at h; linarith


/-- The first-crossing sum, for `X = exp (s² - 3s)` and `λ = θ/d`. -/
lemma sum_wt_bound {c θ s : ℝ} {d : ℕ} (hc : 1 ≤ c) (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2)
    (hθκ : c * θ ≤ (1 / c - c / 2) / 2) (hs : 3 ≤ s) (hd1 : 1 ≤ d)
    (hdle : (d : ℝ) ≤ c * s) :
    ∑ p ∈ Str (exp (s ^ 2 - 3 * s)) 0 1 d, wt (exp (s ^ 2 - 3 * s)) 0 1 p ≤
      (c * s + 1) * exp (-(θ * (1 / c - c / 2) / 2 * s) + (3 * θ / c + θ / 2)) := by
  set X := exp (s ^ 2 - 3 * s) with hX
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hlamd : θ / d * d = θ := div_mul_cancel₀ θ hdpos.ne'
  have hW := sum_wt_le X (θ / d) (exp_pos _) (by positivity) d 0 0 1 le_rfl le_rfl
    (by rw [hlamd]; linarith)
  have hB := B_le (θ / d) (by positivity) d (by rw [hlamd]; exact hθ)
  rw [hlamd] at hB
  simp only [Nat.cast_one, Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at hW
  have h1X : 1 / X = exp (-(s ^ 2 - 3 * s)) := by rw [hX, one_div, ← Real.exp_neg]
  rw [h1X, ← Real.exp_mul] at hW
  -- exponent bound
  have hcs : 0 < c * s := by nlinarith
  have hs0 : 0 ≤ s := by linarith
  have hq : 0 ≤ s ^ 2 - 3 * s := by nlinarith
  have hdiv : θ / (c * s) ≤ θ / d := div_le_div_of_nonneg_left hθ0.le hdpos hdle
  have hid : (s ^ 2 - 3 * s) * (θ / (c * s)) = θ * s * (1 / c) - 3 * θ / c := by
    field_simp
  have hE1 : θ * s * (1 / c) - 3 * θ / c ≤ (s ^ 2 - 3 * s) * (θ / d) := by
    rw [← hid]; exact mul_le_mul_of_nonneg_left hdiv hq
  have hE2 : θ * ((d : ℝ) + 1) / 2 ≤ θ * (c * s + 1) / 2 := by
    have := mul_le_mul_of_nonneg_left (add_le_add_left hdle 1) hθ0.le
    nlinarith
  have hE3 : (d : ℝ) * θ ^ 2 ≤ c * s * θ ^ 2 :=
    mul_le_mul_of_nonneg_right hdle (by positivity)
  have hkey : 0 ≤ θ * s * ((1 / c - c / 2) / 2 - c * θ) :=
    mul_nonneg (mul_nonneg hθ0.le hs0) (by linarith)
  have hexp : -(s ^ 2 - 3 * s) * (θ / d) + (θ * ((d : ℝ) + 1) / 2 + d * θ ^ 2) ≤
      -(θ * (1 / c - c / 2) / 2 * s) + (3 * θ / c + θ / 2) := by
    have e1 : -(s ^ 2 - 3 * s) * (θ / d) = -((s ^ 2 - 3 * s) * (θ / d)) := by ring
    rw [e1]
    have e2 : θ * s * ((1 / c - c / 2) / 2 - c * θ) =
        θ * s * (1 / c) / 2 - θ * c * s / 4 - c * s * θ ^ 2 := by ring
    have e3 : θ * (c * s + 1) / 2 = θ * c * s / 2 + θ / 2 := by ring
    have e4 : θ * (1 / c - c / 2) / 2 * s = θ * s * (1 / c) / 2 - θ * c * s / 4 := by ring
    rw [e2] at hkey
    rw [e3] at hE2
    rw [e4]
    linarith
  have hd1' : (d : ℝ) + 1 ≤ c * s + 1 := by linarith
  calc ∑ p ∈ Str X 0 1 d, wt X 0 1 p
      ≤ exp (-(s ^ 2 - 3 * s) * (θ / d)) * B (θ / ↑d) 0 d := hW
    _ ≤ exp (-(s ^ 2 - 3 * s) * (θ / d)) *
        (((d : ℝ) + 1) * exp (θ * (d + 1) / 2 + d * θ ^ 2)) :=
        mul_le_mul_of_nonneg_left hB (exp_pos _).le
    _ = ((d : ℝ) + 1) * exp (-(s ^ 2 - 3 * s) * (θ / d) + (θ * (d + 1) / 2 + d * θ ^ 2)) := by
        rw [Real.exp_add (-(s ^ 2 - 3 * s) * (θ / d))]; ring
    _ ≤ (c * s + 1) * exp (-(θ * (1 / c - c / 2) / 2 * s) + (3 * θ / c + θ / 2)) := by
        gcongr

/-- The string term. -/
lemma card_Str_bound {s : ℝ} (hs : 3 ≤ s) (n : ℕ) :
    ((Str (exp (s ^ 2 - 3 * s)) 0 1 n).card : ℝ) ≤ exp (s ^ 2) * exp (-s) := by
  have hs0 : 0 < s := by linarith
  have hX : 1 ≤ exp (s ^ 2 - 3 * s) := Real.one_le_exp (by nlinarith)
  have h := card_Str_le_exp (exp (s ^ 2 - 3 * s)) (1 / s) (by positivity) hX n
  rw [← Real.exp_mul, one_div_one_div, ← Real.exp_add] at h
  have he : (s ^ 2 - 3 * s) * (1 + 1 / s) + (1 + s) = s ^ 2 - s - 2 := by
    field_simp
    ring
  rw [he] at h
  rw [← Real.exp_add]
  exact h.trans (Real.exp_le_exp.2 (by linarith))

/-- Deterministic form of Theorem 1. -/
lemma count_bound {c θ : ℝ} (hc : 1 ≤ c) (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2)
    (hθκ : c * θ ≤ (1 / c - c / 2) / 2) (a : ℕ) (ha : 1 ≤ a) (hs : 3 ≤ √(log a)) :
    ((((Finset.Icc 1 a).filter fun b => (len a b : ℝ) ≤ c * √(log a)).card : ℕ) : ℝ) ≤
      a * ((c * √(log a) + 1) *
          exp (-(θ * (1 / c - c / 2) / 2 * √(log a)) + (3 * θ / c + θ / 2)) +
        2 * exp (-√(log a))) := by
  set s := √(log a) with hs_def
  have hlog0 : 0 ≤ log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha)
  have hlog : log (a : ℝ) = s ^ 2 := by rw [hs_def, Real.sq_sqrt hlog0]
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  have haexp : (a : ℝ) = exp (s ^ 2) := by rw [← hlog, Real.exp_log hapos]
  have hcs0 : 0 ≤ c * s := by nlinarith
  set d := ⌊c * s⌋₊ with hd
  have hd1 : 1 ≤ d := Nat.le_floor (by push_cast; nlinarith)
  have hdle : (d : ℝ) ≤ c * s := Nat.floor_le hcs0
  have hfilt : ((Finset.Icc 1 a).filter fun b => (len a b : ℝ) ≤ c * s) =
      (Finset.Icc 1 a).filter fun b => len a b ≤ d :=
    Finset.filter_congr fun b _ => (Nat.le_floor_iff hcs0).symm
  rw [hfilt]
  have hX : 1 ≤ exp (s ^ 2 - 3 * s) := Real.one_le_exp (by nlinarith)
  have hcount := count_le a d (exp (s ^ 2 - 3 * s)) hX
  have hW := sum_wt_bound hc hθ0 hθ hθκ hs hd1 hdle
  have hS := card_Str_bound hs (d + 1)
  rw [← haexp] at hS
  calc _ ≤ _ := hcount
    _ ≤ a * ((c * s + 1) * exp (-(θ * (1 / c - c / 2) / 2 * s) + (3 * θ / c + θ / 2))) +
        2 * (a * exp (-s)) := by gcongr
    _ = _ := by ring

/-- The final inequality, given the eventual domination. -/
lemma final_ineq {c θκ C η s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (h1 : 2 * η ≤ θκ)
    (h2 : 2 * η ≤ 1) (hdom : c * exp C * s + (exp C + 2) ≤ exp (η * s)) :
    (c * s + 1) * exp (-(θκ * s) + C) + 2 * exp (-s) ≤ exp (-(η * s)) := by
  have e1 : exp (-(θκ * s) + C) ≤ exp C * (exp (-(η * s)) * exp (-(η * s))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith
  have e2 : exp (-s) ≤ exp (-(η * s)) * exp (-(η * s)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith
  have hE : 0 ≤ exp (-(η * s)) := (exp_pos _).le
  have hinv : exp (η * s) * exp (-(η * s)) = 1 := by rw [← Real.exp_add]; simp
  have hcs : 0 ≤ c * s + 1 := by positivity
  calc (c * s + 1) * exp (-(θκ * s) + C) + 2 * exp (-s)
      ≤ (c * s + 1) * (exp C * (exp (-(η * s)) * exp (-(η * s)))) +
        2 * (exp (-(η * s)) * exp (-(η * s))) := by gcongr
    _ = (c * exp C * s + (exp C + 2)) * exp (-(η * s)) * exp (-(η * s)) := by ring
    _ ≤ exp (η * s) * exp (-(η * s)) * exp (-(η * s)) := by gcongr
    _ = exp (-(η * s)) := by rw [hinv, one_mul]

lemma lower_tail_of_one_le {c : ℝ} (hc1 : 1 ≤ c) (hc : c < √2) :
    ∃ η > 0, ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
      ((((Finset.Icc 1 a).filter fun b => (len a b : ℝ) ≤ c * √(log a)).card : ℕ) : ℝ) ≤
        a * exp (-(η * √(log a))) := by
  have hc0 : 0 < c := by linarith
  have hc2 : c ^ 2 < 2 := by
    have := (Real.lt_sqrt hc0.le).1 hc
    linarith
  set κ := 1 / c - c / 2 with hκ
  have hκ0 : 0 < κ := by
    have : c / 2 < 1 / c := by rw [lt_div_iff₀ hc0]; nlinarith
    linarith
  set θ := min (1 / 2) (κ / (2 * c)) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθκ : c * θ ≤ κ / 2 := by
    have h := min_le_right (1 / 2 : ℝ) (κ / (2 * c))
    calc c * θ ≤ c * (κ / (2 * c)) := mul_le_mul_of_nonneg_left h hc0.le
      _ = κ / 2 := by field_simp
  set C := 3 * θ / c + θ / 2
  set η := min (θ * κ / 2) 1 / 2 with hη
  have hη0 : 0 < η := by
    have : 0 < θ * κ / 2 := by positivity
    have : 0 < min (θ * κ / 2) 1 := lt_min this one_pos
    linarith
  have hη1 : 2 * η ≤ θ * κ / 2 := by
    have := min_le_left (θ * κ / 2) 1; rw [hη]; linarith
  have hη2 : 2 * η ≤ 1 := by
    have := min_le_right (θ * κ / 2) 1; rw [hη]; linarith
  have hev : ∀ᶠ s : ℝ in atTop,
      3 ≤ s ∧ 0 * s ^ 2 + c * exp C * s + (exp C + 2) ≤ exp (η * s) :=
    (eventually_ge_atTop 3).and (poly_le_exp (by positivity) (by positivity) hη0)
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.1 ((tendsto_sqrt_log.eventually hev).and
    (eventually_ge_atTop 1))
  refine ⟨η, hη0, a₀, fun a ha => ?_⟩
  obtain ⟨⟨hs3, hdom⟩, ha1⟩ := ha₀ a ha
  have hb := count_bound hc1 hθ0 hθ1 hθκ a ha1 hs3
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg a))
  have hf := final_ineq (θκ := θ * κ / 2) (C := C) hc0.le (Real.sqrt_nonneg (log a)) hη1 hη2
    (by simpa using hdom)
  have e : θ * κ / 2 * √(log a) = θ * (1 / c - c / 2) / 2 * √(log a) := by rw [hκ]
  rw [e] at hf
  exact hf

lemma prod_le_card_mul_prod_sub (S : Finset ℕ) :
    (∀ x ∈ S, 2 ≤ x) → ∏ p ∈ S, p ≤ (S.card + 1) * ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m s hlt ih =>
    intro h2
    have hms : m ∉ s := fun hm => lt_irrefl _ (hlt m hm)
    have ih' := ih (fun x hx => h2 x (Finset.mem_insert_of_mem hx))
    have hsub : s ⊆ Finset.Ico 2 m := by
      intro x hx
      exact Finset.mem_Ico.2 ⟨h2 x (Finset.mem_insert_of_mem hx), hlt x hx⟩
    have hcard : s.card ≤ m - 2 := by
      simpa using Finset.card_le_card hsub
    have hm2 : 2 ≤ m := h2 m (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hms, Finset.prod_insert hms, Finset.card_insert_of_notMem hms]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hk : s.card + 1 ≤ m' := by omega
    simp only [Nat.add_sub_cancel]
    set P := ∏ p ∈ s, p
    set Q := ∏ p ∈ s, (p - 1)
    have h1 : (m' + 1) * P ≤ (m' + 1) * ((s.card + 1) * Q) := Nat.mul_le_mul_left _ ih'
    have h2' : (m' + 1) * (s.card + 1) ≤ (s.card + 1 + 1) * m' := by nlinarith
    calc (m' + 1) * P ≤ (m' + 1) * ((s.card + 1) * Q) := h1
      _ = ((m' + 1) * (s.card + 1)) * Q := by ring
      _ ≤ ((s.card + 1 + 1) * m') * Q := Nat.mul_le_mul_right _ h2'
      _ = (s.card + 1 + 1) * (m' * Q) := by ring

lemma card_coprimeNums_eq (a : ℕ) : (coprimeNums a).card = Nat.totient a := by
  rw [← Nat.filter_coprime_Ico_eq_totient a 1]
  unfold coprimeNums
  have : Finset.Icc 1 a = Finset.Ico 1 (1 + a) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [this]

lemma le_totient_mul (a : ℕ) : a ≤ Nat.totient a * (a.primeFactors.card + 1) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  have key := Nat.totient_mul_prod_primeFactors a
  have hP := prod_le_card_mul_prod_sub a.primeFactors
    (fun x hx => (Nat.prime_of_mem_primeFactors hx).two_le)
  have hpos : 0 < ∏ p ∈ a.primeFactors, p :=
    Finset.prod_pos (fun x hx => (Nat.prime_of_mem_primeFactors hx).pos)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc a * ∏ p ∈ a.primeFactors, p
      ≤ a * ((a.primeFactors.card + 1) * ∏ p ∈ a.primeFactors, (p - 1)) :=
        Nat.mul_le_mul_left _ hP
    _ = (a.primeFactors.card + 1) * (a * ∏ p ∈ a.primeFactors, (p - 1)) := by ring
    _ = (a.primeFactors.card + 1) * (Nat.totient a * ∏ p ∈ a.primeFactors, p) := by rw [key]
    _ = Nat.totient a * (a.primeFactors.card + 1) * ∏ p ∈ a.primeFactors, p := by ring

lemma card_primeFactors_le_logb (a : ℕ) (ha : 1 ≤ a) :
    (a.primeFactors.card : ℝ) ≤ logb 2 a := by
  have h1 : 2 ^ a.primeFactors.card ≤ ∏ p ∈ a.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun x hx => (Nat.prime_of_mem_primeFactors hx).two_le)
  have h2 : ∏ p ∈ a.primeFactors, p ≤ a :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd a)
  have h3 : ((2 : ℝ) ^ a.primeFactors.card) ≤ a := by exact_mod_cast h1.trans h2
  rw [le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast ha), Real.rpow_natCast]
  exact h3

theorem card_coprimeNums_ge (a : ℕ) (ha : 1 ≤ a) :
    (a : ℝ) ≤ ((coprimeNums a).card : ℝ) * (logb 2 a + 1) := by
  rw [card_coprimeNums_eq]
  have h1 : (a : ℝ) ≤ (Nat.totient a : ℝ) * ((a.primeFactors.card : ℝ) + 1) := by
    exact_mod_cast le_totient_mul a
  have h2 := card_primeFactors_le_logb a ha
  calc (a : ℝ) ≤ (Nat.totient a : ℝ) * ((a.primeFactors.card : ℝ) + 1) := h1
    _ ≤ (Nat.totient a : ℝ) * (logb 2 a + 1) := by gcongr

/-- **Theorem 1.** For `c < √2`, all but `a · exp(-η √(log a))` numerators have
`L(b, a) > c √(log a)`, for every large `a`. -/
theorem lower_tail {c : ℝ} (hc : c < √2) :
    ∃ η > 0, ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
      ((((Finset.Icc 1 a).filter fun b => (len a b : ℝ) ≤ c * √(log a)).card : ℕ) : ℝ) ≤
        a * exp (-(η * √(log a))) := by
  have h12 : (1 : ℝ) < √2 := (Real.lt_sqrt zero_le_one).2 (by norm_num)
  obtain ⟨η, hη, a₀, h⟩ := lower_tail_of_one_le (le_max_right c 1) (max_lt hc h12)
  refine ⟨η, hη, a₀, fun a ha => le_trans ?_ (h a ha)⟩
  gcongr
  exact le_max_left c 1

/-- Common analytic core of Corollary 2: for a finite set `T` of numerators whose exceptional
set is at most `|T| · R · exp(-η s)`, the sum of lengths is at least `c s |T|`. -/
lemma sum_len_ge_of_tail {a : ℕ} (T : Finset ℕ) {c c' δ η s R : ℝ} (hs : 0 ≤ s)
    (hδ : 0 ≤ δ) (hcc : max c 0 + δ = c')
    (hN : (((T.filter fun b => (len a b : ℝ) ≤ c' * s).card : ℕ) : ℝ) ≤
      T.card * R * exp (-(η * s)))
    (hdom : c' * R ≤ δ * exp (η * s)) :
    c * s * T.card ≤ ∑ b ∈ T, (len a b : ℝ) := by
  have hc' : 0 ≤ c' := by linarith [le_max_right c 0]
  have hsum := sum_len_ge a T (c' * s)
  have hT : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have hE : 0 ≤ exp (-(η * s)) := (exp_pos _).le
  have hinv : exp (η * s) * exp (-(η * s)) = 1 := by rw [← Real.exp_add]; simp
  have h1 : c' * R * exp (-(η * s)) ≤ δ := by
    calc c' * R * exp (-(η * s)) ≤ δ * exp (η * s) * exp (-(η * s)) := by gcongr
      _ = δ := by rw [mul_assoc, hinv, mul_one]
  have h2 : c' * s * (((T.filter fun b => (len a b : ℝ) ≤ c' * s).card : ℕ) : ℝ) ≤
      c' * s * (T.card * R * exp (-(η * s))) :=
    mul_le_mul_of_nonneg_left hN (mul_nonneg hc' hs)
  have h3 : s * T.card * (c' * R * exp (-(η * s))) ≤ s * T.card * δ :=
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hs hT)
  have h4 : c * s * T.card ≤ max c 0 * (s * T.card) := by
    rw [mul_assoc]; exact
    mul_le_mul_of_nonneg_right (le_max_left c 0) (mul_nonneg hs hT)
  have e : c' * s * (T.card * R * exp (-(η * s))) = s * T.card * (c' * R * exp (-(η * s))) := by
    ring
  rw [e] at h2
  have e2 : c' * s * T.card = max c 0 * (s * T.card) + s * T.card * δ := by rw [← hcc]; ring
  linarith

/-- Choice of the auxiliary constant `c'` in Corollary 2. -/
lemma exists_c' {c : ℝ} (hc : c < √2) :
    ∃ c' δ : ℝ, c' < √2 ∧ 0 < δ ∧ max c 0 + δ = c' := by
  have h2 : (0 : ℝ) < √2 := by positivity
  refine ⟨(max c 0 + √2) / 2, (√2 - max c 0) / 2, ?_, ?_, by ring⟩
  · have := max_lt hc h2; linarith
  · have := max_lt hc h2; linarith

/-- **Corollary 2.** `Q(a) ≥ (√2 - o(1)) √(log a)`. -/
theorem mean_lower {c : ℝ} (hc : c < √2) :
    ∀ᶠ a : ℕ in atTop, c * √(log a) ≤ meanLen a := by
  obtain ⟨c', δ, hc', hδ, hcc⟩ := exists_c' hc
  obtain ⟨η, hη, a₀, h⟩ := lower_tail hc'
  have hc'0 : 0 ≤ c' := by linarith [le_max_right c 0]
  have hev : ∀ᶠ s : ℝ in atTop, 0 * s ^ 2 + 0 * s + c' / δ ≤ exp (η * s) :=
    poly_le_exp le_rfl (by positivity) hη
  filter_upwards [tendsto_sqrt_log.eventually hev, eventually_ge_atTop a₀,
    eventually_ge_atTop 1] with a hdom ha₀ ha1
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha1
  have hcard : ((Finset.Icc 1 a).card : ℝ) = a := by simp
  unfold meanLen
  rw [le_div_iff₀ hapos]
  have hdom' : c' * 1 ≤ δ * exp (η * √(log a)) := by
    have := (div_le_iff₀ hδ).1 (by simpa using hdom)
    linarith
  have key := sum_len_ge_of_tail (a := a) (Finset.Icc 1 a) (R := 1) (Real.sqrt_nonneg _) hδ.le hcc
    (by rw [hcard, mul_one]; exact h a ha₀) hdom'
  rw [hcard] at key
  exact key

/-- **Corollary 2**, coprime numerators. -/
theorem mean_lower_coprime {c : ℝ} (hc : c < √2) :
    ∀ᶠ a : ℕ in atTop, c * √(log a) ≤ meanLenCoprime a := by
  obtain ⟨c', δ, hc', hδ, hcc⟩ := exists_c' hc
  obtain ⟨η, hη, a₀, h⟩ := lower_tail hc'
  have hc'0 : 0 ≤ c' := by linarith [le_max_right c 0]
  have hl2 : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have hev : ∀ᶠ s : ℝ in atTop,
      c' / δ / log 2 * s ^ 2 + 0 * s + c' / δ ≤ exp (η * s) :=
    poly_le_exp le_rfl (by positivity) hη
  filter_upwards [tendsto_sqrt_log.eventually hev, eventually_ge_atTop a₀,
    eventually_ge_atTop 1] with a hdom ha₀ ha1
  set s := √(log (a : ℝ)) with hs_def
  have hlog0 : 0 ≤ log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha1)
  have hlog : log (a : ℝ) = s ^ 2 := by rw [hs_def, Real.sq_sqrt hlog0]
  have hmem : 1 ∈ coprimeNums a := by
    simp [coprimeNums, Finset.mem_Icc]; omega
  have hTpos : (0 : ℝ) < (coprimeNums a).card := by
    exact_mod_cast Finset.card_pos.2 ⟨1, hmem⟩
  have hlogb : logb 2 (a : ℝ) = s ^ 2 / log 2 := by rw [Real.logb, hlog]
  have hdom' : c' * (logb 2 a + 1) ≤ δ * exp (η * s) := by
    rw [hlogb]
    have h5 : c' / δ * (s ^ 2 / log 2 + 1) ≤ exp (η * s) := by
      calc c' / δ * (s ^ 2 / log 2 + 1) = c' / δ / log 2 * s ^ 2 + 0 * s + c' / δ := by
            field_simp; ring
        _ ≤ exp (η * s) := hdom
    calc c' * (s ^ 2 / log 2 + 1) = δ * (c' / δ * (s ^ 2 / log 2 + 1)) := by field_simp
      _ ≤ δ * exp (η * s) := by gcongr
  have hN : ((((coprimeNums a).filter fun b => (len a b : ℝ) ≤ c' * s).card : ℕ) : ℝ) ≤
      (coprimeNums a).card * (logb 2 a + 1) * exp (-(η * s)) := by
    have hsub : ((coprimeNums a).filter fun b => (len a b : ℝ) ≤ c' * s) ⊆
        (Finset.Icc 1 a).filter fun b => (len a b : ℝ) ≤ c' * s :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    calc ((((coprimeNums a).filter fun b => (len a b : ℝ) ≤ c' * s).card : ℕ) : ℝ)
        ≤ ((((Finset.Icc 1 a).filter fun b => (len a b : ℝ) ≤ c' * s).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ a * exp (-(η * s)) := h a ha₀
      _ ≤ (coprimeNums a).card * (logb 2 a + 1) * exp (-(η * s)) := by
          gcongr
          exact card_coprimeNums_ge a ha1
  have key := sum_len_ge_of_tail (coprimeNums a) (Real.sqrt_nonneg _) hδ.le hcc hN hdom'
  unfold meanLenCoprime
  rw [le_div_iff₀ hTpos]
  exact key

end PierceLengthMean
