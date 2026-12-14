module

public import PierceDivisors

/-!
# An elementary uniform bound for the reciprocal divisor sum

Weight the divisors by their reciprocals and apply Markov to log d.
The expectation is bounded using the von Mangoldt identity and elementary
counting of multiples. This argument does not need the prime number theorem
or a lower bound on a partial Euler product.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter

noncomputable section

variable {n r d : ℕ}

theorem harmonic_initial (hr : 1 ≤ r) :
    ∑ d ∈ Icc 1 r, (1 : ℝ) / d ≤ 1 + log r := by
  have h := (mu_bounds le_rfl hr).2
  simp only [Nat.cast_one, log_one, sub_zero, mu] at h
  have shift := sum_Ico_add' (fun d : ℕ => (1:ℝ)/d) 1 r 1
  rw [Icc_eq_cons_Ioc hr, sum_cons, Nat.cast_one, div_one]
  have eq : Ioc 1 r = Ico (1+1) (r+1) := by ext; simp; omega
  rw [eq, ← shift]
  simp only [Nat.cast_add_one]
  exact add_le_add_right h _

theorem divisor_sub_log (hn : 0 < n) (t : Finset ℕ) :
    ∑ d ∈ t with d ∣ n, mangoldt d ≤ log n := by
  rw [← mangoldt_sum n]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => mangoldt_nonneg _)
  exact fun _ hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hn.ne'⟩

theorem mangoldt_multiples (n : ℕ) :
    ∑ d ∈ Icc 1 n, (↑(n/d : ℕ) : ℝ) * mangoldt d ≤ n * log n := by
  have count (d : ℕ) :
      (↑(n/d : ℕ) : ℝ) * mangoldt d =
      ∑ i ∈ range n, if d ∣ i+1 then mangoldt d else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples]
  simp_rw [count]
  rw [sum_comm]
  refine le_trans (sum_le_card_nsmul _ _ (log n) ?_) (by simp)
  intro i hi
  rw [← sum_filter]
  exact (divisor_sub_log (Nat.succ_pos i) _).trans
    (Real.log_le_log (by positivity) (by exact_mod_cast mem_range.mp hi))

theorem twice_floor (hd : 1 ≤ d) (hn : d ≤ n) :
    (n : ℝ) / d ≤ 2 * (↑(n/d : ℕ) : ℝ) := by
  have h := Nat.div_pos hn hd
  have b := Nat.lt_mul_div_succ n hd
  have h' : n ≤ 2 * (n/d) * d := by nlinarith
  exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast h')

/-- Explicit form of the first bound in (2.10), even including prime powers. -/
theorem mangoldt_initial (hn : 1 ≤ n) :
    ∑ d ∈ Icc 1 n, mangoldt d / d ≤ 2 * log n := by
  rw [← mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < n),
    mul_left_comm (n:ℝ) 2, mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mangoldt_multiples n)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨l, r⟩ := mem_Icc.mp hd
  rw [← mul_div_assoc, mul_div_right_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (twice_floor l r) (mangoldt_nonneg _)

theorem mangoldt_initial_real {x : ℝ} (hx : 1 ≤ x) :
    ∑ d ∈ Icc 1 ⌊x⌋₊, mangoldt d / d ≤ 2 * log x := by
  have h := (Nat.one_le_floor_iff x).mpr hx
  exact (mangoldt_initial h).trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (Nat.floor_le (by linarith))) (by norm_num))

theorem mangoldt_divisors (h : 1 ≤ log n) :
    ∑ d ∈ n.divisors, mangoldt d / d ≤ 2 * log (log n) + 1 := by
  rw [← sum_filter_add_sum_filter_not _ (fun d : ℕ => (d:ℝ) ≤ log n)]
  refine add_le_add ((sum_le_sum_of_subset_of_nonneg ?_ ?_).trans (mangoldt_initial_real h)) ?_
  · intro d hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, Nat.le_floor (mem_filter.mp hd).2⟩
  · intro d _ _
    exact div_nonneg (mangoldt_nonneg d) (by positivity)
  · have hp : 0 < log n := by linarith
    have b : ∑ d ∈ n.divisors, mangoldt d / log n = 1 := by
      simp only [div_eq_mul_inv, ← sum_mul, mangoldt_sum, mul_inv_cancel₀ hp.ne']
    rw [← b]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun d _ _ => div_nonneg (mangoldt_nonneg d) hp.le))
    intro d hd
    exact div_le_div_of_nonneg_left (mangoldt_nonneg d) hp (le_of_not_ge (mem_filter.mp hd).2)

theorem harmonic_bound_at (hn : 0 < n) {y : ℝ} (hy : 0 < y)
    (hg : ∑ d ∈ n.divisors, mangoldt d / d ≤ y/2) : harmonic n ≤ 2 * (1 + y) := by
  have h0 : 0 < harmonic n := by linarith [harmonic_one_le hn]
  have h1 : (∑ d ∈ n.divisors.filter (fun d : ℕ => log (d:ℝ) ≤ y), (1:ℝ)/d) ≤ 1+y := by
    have he := (Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr hy.le)
    have hf : (⌊exp y⌋₊ : ℝ) ≤ exp y := Nat.floor_le (Real.exp_pos _).le
    have hl : log (⌊exp y⌋₊ : ℝ) ≤ y := (Real.log_le_iff_le_exp (by positivity)).mpr hf
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity))
      ((harmonic_initial he).trans (by linarith))
    intro d hd
    obtain ⟨h, hp⟩ := mem_filter.mp hd
    have pd := Nat.pos_of_mem_divisors h
    exact mem_Icc.mpr ⟨pd, Nat.le_floor ((Real.log_le_iff_le_exp (by positivity)).mp hp)⟩
  have h2 : (∑ d ∈ n.divisors.filter (fun d : ℕ => ¬log (d:ℝ) ≤ y), (1:ℝ)/d) ≤ harmonic n / 2 := by
    rw [← mul_le_mul_iff_right₀ hy, mul_sum]
    have b := (log_average n).trans (mul_le_mul_of_nonneg_right hg h0.le)
    rw [div_mul_eq_mul_div, mul_div_assoc] at b
    refine le_trans (sum_le_sum ?_) (le_trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
        div_nonneg (Real.log_natCast_nonneg _) (by positivity))) b)
    intro d hd
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (le_of_not_ge (mem_filter.mp hd).2) (by positivity)
  have he := sum_filter_add_sum_filter_not n.divisors (fun d : ℕ => log (d:ℝ) ≤ y) (fun d => 1/(d:ℝ))
  unfold harmonic at h2 ⊢
  linarith

theorem harmonic_bound (hn : 0 < n) (h : 1 ≤ log n) :
    harmonic n ≤ 6 + 8 * log (log n) := by
  have hl := Real.log_nonneg h
  have b := harmonic_bound_at hn (show 0 < 2 * (2 * log (log n) + 1) by positivity)
    (by linarith [mangoldt_divisors h])
  linarith


theorem squarefree_harmonic (hn : 0 < n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ)) ≤ harmonic n := by
  let f (s : Finset ℕ) := ∏ a ∈ s, a
  have inj : Set.InjOn f ↑n.primeFactors.powerset := by
    intro a ha b hb eq
    have h (s : Finset ℕ) (hs : s ∈ n.primeFactors.powerset) :
        (f s).primeFactors = s :=
      Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
    exact (h a ha).symm.trans ((congrArg Nat.primeFactors eq).trans (h b hb))
  have sub : n.primeFactors.powerset.image f ⊆ n.divisors := by
    intro d hd
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ id (mem_powerset.mp hs)).trans
      (Nat.prod_primeFactors_dvd n), hn.ne'⟩
  rw [prod_one_add, harmonic]
  refine sum_le_sum_of_injOn f inj sub (fun s _ => ?_) (fun _ _ _ => by positivity)
  simp [f, prod_inv_distrib]

/-- The partial Euler product for squares is bounded by telescoping over all
integers from 2 to the largest prime. -/
theorem square_product (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    ∏ p ∈ s, ((p : ℝ)^2 / ((p : ℝ)^2-1)) ≤ 2 := by
  let g (p : ℕ) := (p : ℝ)^2 / ((p : ℝ)^2-1)
  have aux (k : ℕ) (hk : 1 ≤ k) : ∏ p ∈ Icc 2 k, g p = (2 * k : ℝ) / (k + 1) := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [← Ico_add_one_right_eq_Icc, prod_Ico_succ_top (by omega), Ico_add_one_right_eq_Icc, ih]
      unfold g
      rw [Nat.cast_add_one]
      have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
      have h2 : (0:ℝ) < (k+1:ℝ)^2 - 1 := by nlinarith
      field_simp
      ring
  let k := s.sup id + 1
  have hk : 1 ≤ k := Nat.succ_pos _
  have h (p : ℕ) (hp : p ∈ Icc 2 k) : 1 ≤ g p := by
    have hl : (2:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    exact (one_le_div (by nlinarith : 0 < (p:ℝ)^2 - 1)).mpr (by linarith)
  have sub : s ⊆ Icc 2 k := fun p hp =>
    mem_Icc.mpr ⟨hs p hp, (le_sup (f := id) hp).trans (Nat.le_succ _)⟩
  refine le_trans (prod_le_prod_of_subset_of_one_le₀ sub (fun p hp => zero_le_one.trans (h p (sub hp)))
    (fun p hp _ => h p hp)) ?_
  rw [aux k hk]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

theorem totient_ratio (hn : 0 < n) :
    (n : ℝ) / n.totient = ∏ p ∈ n.primeFactors, ((p:ℝ) / ((p:ℝ)-1)) := by
  have hp : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have pos : 0 < ∏ p ∈ n.primeFactors, ((p:ℝ)-1) := by
    refine prod_pos fun p h => sub_pos.mpr ?_
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt
  rw [prod_div_distrib, div_eq_div_iff hp.ne' pos.ne']
  have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.totient_mul_prod_primeFactors n)
  simp only [Nat.cast_mul, Nat.cast_prod] at h
  rw [mul_comm _ (n.totient:ℝ), h]
  congr 1
  exact prod_congr rfl (fun p h => by
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors h).pos, Nat.cast_one])

theorem totient_harmonic (hn : 0 < n) : (n : ℝ) / n.totient ≤ 2 * harmonic n := by
  rw [totient_ratio hn]
  refine le_trans (le_of_eq ?_) (mul_le_mul (square_product n.primeFactors (fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).two_le)) (squarefree_harmonic hn)
    (prod_nonneg (fun _ _ => by positivity)) (by norm_num))
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have h : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have h1 : 0 < (p:ℝ)^2 - 1 := by nlinarith
  have h2 : 0 < (p:ℝ)-1 := by linarith
  field_simp
  ring

theorem reduced_cost (hn : 0 < n) :
    (n:ℝ) / (reduced n).card ≤ 2 * harmonic n := by
  rw [card_reduced_eq]
  exact totient_harmonic hn

end

end Paper
end PierceResidues
