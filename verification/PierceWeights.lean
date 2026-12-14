module

public import PierceInversion
public import PierceFourier
public import Mathlib.Data.Nat.Factorization.LCM

/-!
# Finite inversion of the extra prime exponents

The linear functional is the difference between the actual and model
word laws. One prime power at a time, start with the test for the largest
possible exponent and add at most e corrections of norm ≤ 2. The exact
exponent tests use finite Fourier inversion with modulus larger than every
exponent under consideration. There is no limiting argument.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset ZMod AddChar

noncomputable section

variable {N M A D X b p k : ℕ} {E : ℝ}

/-- Completely multiplicative on positive arguments, with phases supported
at the primes of N. Values at zero have no role. -/
structure Weight (N : ℕ) where
  eval : ℕ → ℂ
  unit : ∀ a : ℕ, 0 < a → ‖eval a‖ = 1
  mul : ∀ a b : ℕ, 0 < a → 0 < b → eval (a*b) = eval a * eval b
  away : ∀ p : ℕ, p.Prime → ¬p ∣ N → eval p = 1

instance : CoeFun (Weight N) (fun _ => ℕ → ℂ) := ⟨Weight.eval⟩

def trivialWeight (N : ℕ) : Weight N :=
  ⟨fun _ => 1, fun _ _ => norm_one, fun _ _ _ _ => (one_mul _).symm, fun _ _ _ => rfl⟩

def twist (ω : Weight N) (prime : p.Prime) (hp : p ∣ N) {q : ℕ} [NeZero q] (t : ZMod q) : Weight N where
  eval a := ω a * stdAddChar ((a.factorization p : ZMod q) * t)
  unit a ha := by rw [norm_mul, ω.unit a ha, Fourier.char_norm, mul_one]
  mul a b ha hb := by
    rw [ω.mul a b ha hb, Nat.factorization_mul ha.ne' hb.ne',
      Finsupp.add_apply, Nat.cast_add, add_mul, map_add_eq_mul]
    ring
  away r hr h := by
    have hd : ¬p ∣ r := fun h' => h (by
      rcases (Nat.dvd_prime hr).mp h' with h1 | e
      · exact False.elim (prime.ne_one h1)
      · exact e ▸ hp)
    rw [ω.away r hr h, Nat.factorization_eq_zero_of_not_dvd hd, Nat.cast_zero, zero_mul,
      map_zero_eq_one, one_mul]

abbrev WordTest := Finset ℕ → ℂ

def discrepancy (M X : ℕ) : WordTest →ₗ[ℂ] ℂ where
  toFun f := (∑ m ∈ full M, f (digits M X m)) / (M:ℂ) -
    ∑ u ∈ words 1 X, (mass 1 X u : ℂ) * f u
  map_add' f g := by simp only [Pi.add_apply, mul_add, sum_add_distrib, add_div]; ring
  map_smul' z f := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm _ z, ← mul_sum]
    ring

theorem discrepancy_congr (M : ℕ) (hX : 1 ≤ X) {f g : WordTest}
    (h : ∀ u ∈ words 1 X, f u = g u) : discrepancy M X f = discrepancy M X g := by
  change (∑ m ∈ full M, f (digits M X m)) / _ - _ =
    (∑ m ∈ full M, g (digits M X m)) / _ - _
  refine congrArg₂ (· - ·) (congrArg (· / (M : ℂ)) (sum_congr rfl ?_)) (sum_congr rfl ?_)
  · intro m hm
    exact h _ (mem_words.mpr (digits_subset hX (mem_Icc.mp hm).2))
  · intro u hu
    exact congrArg ((mass 1 X u : ℂ) * ·) (h u hu)

def weighted (ω : Weight N) (A D : ℕ) (f : Record → ℂ) : WordTest :=
  fun u => ω (product u) * f (record A D u)

/-- The denominator in the arithmetic statistic is A, the actual grid
denominator is M, and the permitted phases may use the primes of N. -/
def weightedAt (N M A D X : ℕ) (E : ℝ) : Prop :=
  ∀ (ω : Weight N) (f : Record → ℂ) (B : ℝ), 0 ≤ B → (∀ a, ‖f a‖ ≤ B) →
    ‖discrepancy M X (weighted ω A D f)‖ ≤ B * E

theorem unweight (h : weightedAt N M A D X E) : recordLawAt M X (record A D) E := by
  intro f hf
  have aux := h (trivialWeight N) (fun r => (f r : ℂ)) 1 zero_le_one
    (fun r => by simpa [Real.norm_eq_abs] using hf r)
  have eq : discrepancy M X (weighted (trivialWeight N) A D (fun r => (f r : ℂ))) =
      ((avg (full M) (fun m => f (record A D (digits M X m))) -
         model 1 X (fun u => f (record A D u)) : ℝ) : ℂ) := by
    simp [discrepancy, weighted, trivialWeight, avg, model, full_card]
  rw [eq, Complex.norm_real, Real.norm_eq_abs, one_mul] at aux
  exact aux

theorem exponent_filter {q : ℕ} [NeZero q] {i j : ℕ} (hi : i < q) (hj : j < q) :
    (∑ t : ZMod q, stdAddChar (-((i : ZMod q)*t)) * stdAddChar ((j : ZMod q)*t)) =
    if j = i then (q : ℂ) else 0 := by
  have iff : -(i : ZMod q) + (j : ZMod q) = 0 ↔ j = i := by
    rw [add_comm, ← sub_eq_add_neg, sub_eq_zero]
    constructor
    · intro e
      have h := congrArg ZMod.val e
      rwa [ZMod.val_natCast_of_lt hj, ZMod.val_natCast_of_lt hi] at h
    · exact fun e => by rw [e]
  simp_rw [← map_add_eq_mul, ← neg_mul, ← add_mul, Fourier.orth, iff]

theorem weighted_exact (hX : 1 ≤ X) (h : weightedAt N M A D X E)
    (ω : Weight N) (hp : p.Prime) (hd : p ∣ N) (i : ℕ)
    (f : Record → ℂ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ r, ‖f r‖ ≤ B) :
    ‖discrepancy M X (fun u =>
      if (product u).factorization p = i then weighted ω A D f u else 0)‖ ≤ B * E := by
  let q := i + product (Ico 1 X) + 1
  have hq : 0 < q := Nat.succ_pos _
  have : NeZero q := ⟨hq.ne'⟩
  let v (t : ZMod q) := stdAddChar (-((i : ZMod q)*t))
  let G : WordTest := fun u =>
    if (product u).factorization p = i then weighted ω A D f u else 0
  have eq : discrepancy M X ((q:ℂ) • G) =
      discrepancy M X (∑ t : ZMod q, v t • weighted (twist ω hp hd t) A D f) := by
    refine discrepancy_congr M hX fun u hu => ?_
    have d := prod_dvd_prod_of_subset _ _ id (mem_words.mp hu)
    have pp : 0 < product (Ico 1 X) := product_pos (X := X) subset_rfl
    have b : product u ≤ product (Ico 1 X) := Nat.le_of_dvd pp d
    have a := Nat.mul_factorization_le (n := product u) (p := p)
    have h1 : i < q := by unfold q; omega
    have h2 : (product u).factorization p < q := by
      have := Nat.le_mul_of_pos_left ((product u).factorization p) hp.pos
      unfold q
      omega
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, G, v, weighted, twist]
    have aux := exponent_filter h1 h2
    rw [show (∑ t : ZMod q, stdAddChar (-((i : ZMod q)*t)) *
        (ω (product u) * stdAddChar (((product u).factorization p : ZMod q) * t) *
        f (record A D u))) =
        (∑ t : ZMod q, stdAddChar (-((i : ZMod q)*t)) *
          stdAddChar (((product u).factorization p : ZMod q) * t)) *
          (ω (product u) * f (record A D u)) by
            rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring, aux]
    split <;> simp
  rw [_root_.map_smul, map_sum] at eq
  have qpos : 0 < (q : ℝ) := by positivity
  change ‖discrepancy M X G‖ ≤ _
  rw [← mul_le_mul_iff_right₀ qpos, ← Complex.norm_natCast, ← norm_smul, eq]
  refine (norm_sum_le _ _).trans ?_
  rw [Complex.norm_natCast]
  simpa only [card_univ, ZMod.card, nsmul_eq_mul] using
    sum_le_card_nsmul univ (fun t : ZMod q =>
      ‖discrepancy M X (v t • weighted (twist ω hp hd t) A D f)‖) (B*E) (fun t _ => by
        rw [_root_.map_smul, norm_smul, show ‖v t‖ = 1 from Fourier.char_norm _, one_mul]
        exact h _ f B hB hf)


theorem extra_prime {P : ℕ} (ha : 0 < A) (ht : 0 < P) (hp : p.Prime) (k : ℕ) :
    Nat.gcd (A*p^k) P = Nat.gcd A P * p ^ min k (P.factorization p - A.factorization p) := by
  have hpa := hp.pos
  have hg := Nat.gcd_pos_of_pos_left P ha
  have hg' := Nat.gcd_pos_of_pos_left P (show 0 < A*p^k by positivity)
  apply Nat.factorization_inj hg'.ne' (show _ ≠ 0 by positivity)
  rw [Nat.factorization_gcd (by positivity) ht.ne', Nat.factorization_mul ha.ne' (by positivity),
    Nat.factorization_mul hg.ne' (by positivity), Nat.factorization_gcd ha.ne' ht.ne',
    hp.factorization_pow, hp.factorization_pow]
  ext q
  by_cases eq : p = q
  · subst q
    simp only [Finsupp.inf_apply, Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  · simp [Finsupp.single_eq_of_ne (Ne.symm eq)]

def adjust (p i : ℕ) (r : Record) : Record := (r.1, r.2 * p^i)

def highest (A p k : ℕ) (r : Record) : Record :=
  if r.2.factorization p < A.factorization p then r else adjust p k r

def correction (A p k i : ℕ) (f : Record → ℂ) (r : Record) : ℂ :=
  f (adjust p i r) - f (highest A p k r)

theorem correction_bound (A p k i : ℕ) {B : ℝ} {f : Record → ℂ}
    (hf : ∀ r, ‖f r‖ ≤ B) (r : Record) :
    ‖correction A p k i f r‖ ≤ 2*B :=
  (norm_sub_le _ _).trans ((add_le_add (hf _) (hf _)).trans (two_mul B).ge)

theorem prime_test (ha : 0 < A) (hp : p.Prime) (k : ℕ)
    (f : Record → ℂ) {u : Finset ℕ} (hu : 0 < product u) (D : ℕ) :
    f (record (A*p^k) D u) = f (highest A p k (record A D u)) +
      ∑ i ∈ range k, if (product u).factorization p = A.factorization p + i then
        correction A p k i f (record A D u) else 0 := by
  let a := A.factorization p
  let t := (product u).factorization p
  have eq : record (A*p^k) D u = adjust p (min k (t-a)) (record A D u) :=
    Prod.ext rfl (extra_prime ha hu hp _)
  have e : (record A D u).2.factorization p = min a t := by
    simp [record, Nat.factorization_gcd ha.ne' hu.ne', a, t]
  rw [eq]
  by_cases b : a ≤ t ∧ t < a + k
  · rw [sum_eq_single_of_mem (t-a) (mem_range.mpr (by omega)) ?_, ite_eq_left
      (show (product u).factorization p = A.factorization p + (t-a) from
        (Nat.add_sub_of_le b.1).symm), min_eq_right (by omega : t-a ≤ k), correction]
    · ring
    · intro i _ hi
      exact ite_eq_right (show ¬ t = a + i by omega)
  · rw [sum_eq_zero, add_zero]
    · unfold highest
      rw [e]
      change _ = f (if min a t < a then _ else _)
      by_cases h : t < a
      · rw [ite_eq_left (by omega), Nat.sub_eq_zero_of_le h.le, min_eq_right (Nat.zero_le k)]
        simp [adjust]
      · rw [ite_eq_right (by omega), min_eq_left (by omega : k ≤ t-a)]
    · intro i hi
      exact ite_eq_right (show ¬ t = a + i by have := mem_range.mp hi; omega)

theorem weighted_prime (ha : 0 < A) (hX : 1 ≤ X) (hp : p.Prime) (hd : p ∣ N)
    (h : weightedAt N M A D X E) (k : ℕ) :
    weightedAt N M (A*p^k) D X ((2*(k:ℝ)+1) * E) := by
  intro ω f B hB hf
  let F := weighted ω A D (fun r => f (highest A p k r))
  let Q (i : ℕ) : WordTest := fun u =>
    if (product u).factorization p = A.factorization p + i then
      weighted ω A D (correction A p k i f) u else 0
  have eq : discrepancy M X (weighted ω (A*p^k) D f) =
      discrepancy M X (F + ∑ i ∈ range k, Q i) := by
    refine discrepancy_congr M hX fun u hu => ?_
    simp only [F, Q, weighted, Pi.add_apply, Finset.sum_apply]
    rw [prime_test ha hp k f (product_pos (mem_words.mp hu)) D, mul_add, mul_sum]
    simp only [mul_ite, mul_zero]
  have base : ‖discrepancy M X F‖ ≤ B * E := h _ _ _ hB (fun _ => hf _)
  have change : ‖∑ i ∈ range k, discrepancy M X (Q i)‖ ≤ (k : ℝ) * (2*B*E) := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [card_range, nsmul_eq_mul] using sum_le_card_nsmul (range k)
      (fun i => ‖discrepancy M X (Q i)‖) (2*B*E)
      (fun i _ => weighted_exact hX h ω hp hd (A.factorization p + i) _
        (by positivity) (correction_bound A p k i hf))
  rw [eq, map_add, map_sum]
  exact (norm_add_le _ _).trans ((add_le_add base change).trans (le_of_eq (by ring)))

theorem tau_mul {a b : ℕ} (hab : a.Coprime b) : tau (a*b) = tau a * tau b := by
  simp only [tau, ← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab, Nat.cast_mul]

/-- Recover the gcd at A*b, with the phases still available. -/
theorem weighted_extend (hX : 1 ≤ X) (hb : 0 < b) (hd : b ∣ N) (ha : 0 < A)
    (h : weightedAt N M A D X E) : weightedAt N M (A*b) D X (tau (b^2) * E) := by
  induction b using Nat.recOnPosPrimePosCoprime generalizing A E with
  | zero => omega
  | one => simpa [tau] using h
  | prime_pow p k hp hk =>
    have d := (dvd_pow_self p hk.ne').trans hd
    rw [← pow_mul, tau_prime_pow hp, Nat.cast_mul, Nat.cast_ofNat, mul_comm (k:ℝ) 2]
    exact weighted_prime ha hX hp d h k
  | coprime a b ha' hb' hab ia ib =>
    have u := ia (by omega) ((dvd_mul_right _ _).trans hd) ha h
    have v := ib (by omega) ((dvd_mul_left _ _).trans hd) (by positivity) u
    rw [← mul_assoc, mul_pow, tau_mul (hab.pow 2 2), mul_comm (tau (a^2)), mul_assoc (tau (b^2))]
    exact v


/-- The precise remaining comparison in Section 6 before recovering gcds. -/
def weightedGrids (N D X : ℕ) (E : ℝ) : Prop :=
  (∀ M : ℕ, M ∣ N → (0.99 : ℝ) * Real.log N ≤ Real.log M →
    weightedAt N M M D X E) ∧ terminated N X (full N) ≤ E

theorem recover_grids (hn : 0 < N) (hX : 1 ≤ X) (h : weightedGrids N D X E) :
    subgridAt N D X E := by
  refine ⟨?_, h.2⟩
  intro b hb hlog
  have hd := Nat.dvd_of_mem_divisors hb
  have hp := Nat.pos_of_mem_divisors hb
  have hm := Nat.div_pos (Nat.le_of_dvd hn hd) hp
  have hl : 0.99 * Real.log N ≤ Real.log ((N/b : ℕ) : ℝ) := by
    have eq : Real.log ((N/b : ℕ) : ℝ) + Real.log b = Real.log N := by
      rw [← Real.log_mul (by positivity) (by positivity), ← Nat.cast_mul, Nat.div_mul_cancel hd]
    linarith
  have r := h.1 (N / b) (Nat.div_dvd_of_dvd hd) hl
  have w := weighted_extend hX hp hd hm r
  rw [Nat.div_mul_cancel hd] at w
  exact unweight w

open Filter Real

/-- The large-cutoff weighted comparison suffices for the two main results.
No assumptions about small cutoffs, the starting gcd or coprime grids. -/
def LargeComparison : Prop :=
  ∃ D : ℕ, 2 ≤ D ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ X, cutoffRange N X → log N < 17 * log (X:ℝ)^2 →
      weightedGrids N D X (C * exp (-c * (log N / log X)))

theorem weightedGrids.mono {F : ℝ} (h : weightedGrids N D X E) (e : E ≤ F) :
    weightedGrids N D X F :=
  ⟨fun M hd hl ω f B hB hf => (h.1 M hd hl ω f B hB hf).trans
    (mul_le_mul_of_nonneg_left e hB), h.2.trans e⟩

theorem comparison_of_large (h : LargeComparison) : Comparison := by
  obtain ⟨D, hd, c, C, hc, hC, top⟩ := h
  let r := min c (1/400)
  have hr : 0 < r := lt_min hc (by norm_num)
  have hl : r ≤ 1/400 := min_le_right _ _
  refine ⟨D, hd, r/2, 2*C + 12, by positivity, by positivity, ?_⟩
  filter_upwards [top, comparison_short, uniform_lift hr hl hC.le, eventually_gt_atTop 0]
    with N hN small lift hn X hX
  have h1 := Real.log_natCast_nonneg X
  have h2 : 0 ≤ log N / log X := div_nonneg (Real.log_natCast_nonneg N) h1
  rcases le_or_gt (17 * log (X:ℝ)^2) (log N) with le | gt
  · exact (small D X hX le).mono (mul_le_mul (by linarith)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) h2))
      (Real.exp_pos _).le (by positivity))
  · have e := (hN X hX gt).mono (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (show r ≤ c from min_le_left _ _)) h2)) hC.le)
    exact (lift D X hX (recover_grids hn (by linarith [hX.1]) e)).mono
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

theorem main_of_large (h : LargeComparison) : Main :=
  main_of_comparison (comparison_of_large h)

end

end Paper
end PierceResidues
