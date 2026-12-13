module

public import PierceDigits
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Finite Fourier estimates for Pierce expansions

These statements concern the character sums, projection matrices and
multiplicity estimates of Section 3. See README.md for the precise scope.
The normalization of each operator is displayed in its definition.
-/

@[expose] public section

namespace PierceResidues.Fourier

open Finset ZMod AddChar
open scoped ComplexConjugate
noncomputable section

variable {N : ℕ} [NeZero N]

theorem char_norm (x : ZMod N) : ‖stdAddChar x‖ = 1 := by
  simp [stdAddChar_apply]

theorem orth (x : ZMod N) : ∑ t : ZMod N, stdAddChar (x * t) =
    if x = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · simp only [h, zero_mul, map_zero_eq_one, sum_const, card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N h)

/-- Parseval over any subset of the D lifts, with counting measure. -/
theorem restricted_parseval (S : Finset (ZMod N)) (f : ZMod N → ℂ) :
    (∑ r : ZMod N, ‖∑ x ∈ S, stdAddChar (x*r) * f x‖ ^ 2) =
      N * ∑ x ∈ S, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, map_mul,
    ← AddChar.map_neg_eq_conj, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  have aux (y r : ZMod N) :
      stdAddChar (x*r) * f x * (stdAddChar (-(y*r)) * conj (f y)) =
      stdAddChar ((x-y)*r) * (f x * conj (f y)) := by
    rw [mul_mul_mul_comm, ← map_add_eq_mul, sub_mul, sub_eq_add_neg]
  simp_rw [aux, ← sum_mul, orth, sub_eq_zero]
  simp [hx, ite_mul]

/-- Orthogonal projection on one fiber expressed in lift coordinates. -/
def project (S : Finset (ZMod N)) (r : ZMod N) (f : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  stdAddChar (-(x*r)) * ((∑ y ∈ S, stdAddChar (y*r) * f y) / S.card)

theorem project_formula (S : Finset (ZMod N)) (r : ZMod N) (f : ZMod N → ℂ)
    (x : ZMod N) :
    project S r f x = (∑ y ∈ S, stdAddChar ((y-x)*r) * f y) / S.card := by
  simp only [project, ← mul_div_assoc, mul_sum, ← mul_assoc,
    ← map_add_eq_mul, sub_eq_neg_add, add_mul, neg_mul]

theorem project_inner (S : Finset (ZMod N)) (r : ZMod N) (f : ZMod N → ℂ)
    (h : S.Nonempty) :
    ∑ x ∈ S, stdAddChar (x*r) * (f x - project S r f x) = 0 := by
  have hh : (S.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  simp only [project, mul_sub, sum_sub_distrib, ← mul_assoc, ← map_add_eq_mul,
    add_neg_cancel, map_zero_eq_one, one_mul, sum_const, nsmul_eq_mul]
  field_simp
  ring

theorem project_energy (S : Finset (ZMod N)) (r : ZMod N) (f : ZMod N → ℂ)
    (h : S.Nonempty) :
    ∑ x ∈ S, ‖project S r f x‖ ^ 2 =
       ‖∑ x ∈ S, stdAddChar (x*r) * f x‖ ^ 2 / S.card := by
  have hh : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  simp only [project, norm_mul, norm_div, Complex.norm_natCast, char_norm,
    one_mul, sum_const, nsmul_eq_mul]
  field_simp

/-- Equation (3.5) on one fiber. No assumption about which lifts are units. -/
theorem frame (S : Finset (ZMod N)) (h : S.Nonempty) (f : ZMod N → ℂ) :
    (∑ r : ZMod N, ∑ x ∈ S, ‖project S r f x‖ ^ 2) =
      (N : ℝ) / S.card * ∑ x ∈ S, ‖f x‖ ^ 2 := by
  simp only [project_energy S _ _ h, ← sum_div, restricted_parseval]
  ring

/-- The missing-lift case, including p = 2. -/
theorem one_omitted (x r : ZMod N) (hr : r ≠ 0) :
    ‖(∑ t ∈ univ.erase x, stdAddChar (t*r)) / ((N:ℝ)-1 : ℝ)‖ =
        1 / |(N:ℝ)-1| := by
  have ht : ∑ t : ZMod N, stdAddChar (t*r) = 0 := by
    simpa [mul_comm r, hr] using orth r
  rw [sum_erase_eq_sub (mem_univ x), ht, zero_sub, norm_div, norm_neg,
    char_norm, Complex.norm_real, Real.norm_eq_abs]

/-- The sum over all fibers with the same cardinality h, in lift coordinates. -/
theorem full_frame {ι : Type*} [Fintype ι] (S : ι → Finset (ZMod N))
    (f : ι → ZMod N → ℂ) (h : ℕ) (hn : 0 < h) (he : ∀ i, (S i).card = h) :
    (∑ r : ZMod N, ∑ i : ι, ∑ x ∈ S i, ‖project (S i) r (f i) x‖ ^ 2) =
      (N : ℝ) / h * ∑ i : ι, ∑ x ∈ S i, ‖f i x‖ ^ 2 := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi : (S i).Nonempty := card_pos.mp ((he i).symm ▸ hn : 0 < (S i).card)
  rw [frame _ hi, he i]

/-- A character sum over the units of any modulus costs at most the
square root of the modulus, without primitivity of the character. -/
theorem gauss_bound (χ : DirichletCharacter ℂ N) (r : (ZMod N)ˣ) :
    ‖∑ x : ZMod N, stdAddChar (x * r.val) * χ x‖ ^ 2 ≤ (N : ℝ) := by
  have h := restricted_parseval (univ : Finset (ZMod N)) χ
  have hc (t : (ZMod N)ˣ) :
      ‖∑ x : ZMod N, stdAddChar (x * t.val) * χ x‖ =
      ‖∑ x : ZMod N, stdAddChar x * χ x‖ := by
    have he : (∑ x : ZMod N, stdAddChar (x * t.val) * χ x) =
        χ (↑(t⁻¹)) * ∑ x : ZMod N, stdAddChar x * χ x := by
      rw [mul_sum]
      refine Fintype.sum_equiv t.mulRight _ _ fun x => ?_
      rw [t.mulRight_apply, ← mul_assoc, mul_comm (χ _), mul_assoc,
        ← map_mul]
      simp [mul_left_comm]
    rw [he, norm_mul, χ.unit_norm_eq_one _, one_mul]
  have hbound :
      (∑ x : ZMod N, ‖χ x‖ ^ 2) * ‖∑ x : ZMod N, stdAddChar x * χ x‖ ^ 2 ≤
      ∑ t : ZMod N, ‖∑ x : ZMod N, stdAddChar (x*t) * χ x‖ ^ 2 := by
    rw [sum_mul]
    refine sum_le_sum fun t _ => ?_
    by_cases ht : IsUnit t
    · obtain ⟨u, rfl⟩ := ht
      rw [hc u, χ.unit_norm_eq_one _, one_pow, one_mul]
    · rw [χ.map_nonunit ht, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
      exact sq_nonneg _
  have hp : 0 < ∑ x : ZMod N, ‖χ x‖ ^ 2 :=
    sum_pos' (fun _ _ => by positivity) ⟨1, mem_univ _, by simp⟩
  rw [hc r]
  rw [h, mul_comm (N:ℝ)] at hbound
  exact le_of_mul_le_mul_left hbound hp

/-- Local mean of the character in a prime coordinate. -/
def charMean (S : Finset (ZMod N)) (u : ZMod N) : ℂ :=
  (∑ t ∈ S, stdAddChar (t*u)) / S.card

theorem mean_le (hp : N.Prime) (S : Finset (ZMod N)) (u : ZMod N) (hu : u ≠ 0)
    (hs : S = univ ∨ ∃ x, S = univ.erase x) :
    ‖charMean S u‖ ≤ 1 / (N.totient : ℝ) := by
  rcases hs with rfl|⟨x, rfl⟩
  · have ht : ∑ t : ZMod N, stdAddChar (t*u) = 0 := by simpa [mul_comm u, hu] using orth u
    rw [charMean, ht, zero_div, norm_zero]
    positivity
  · have hN : 1 ≤ N := hp.one_lt.le
    have he : (((univ.erase x).card : ℕ) : ℂ) = (((N : ℝ)-1 : ℝ) : ℂ) := by
      simp [card_erase_of_mem, ZMod.card, Nat.cast_sub hN]
    rw [charMean, he, one_omitted _ _ hu, Nat.totient_prime hp, Nat.cast_sub hN, Nat.cast_one,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hN : (1:ℝ) ≤ N))]

/-- Factor the independent coordinates of the lifts in the vanished part. -/
theorem factor_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) [∀ i, NeZero (p i)] (S : ∀ i, Finset (ZMod (p i)))
    (u : ∀ i, ZMod (p i)) :
    (∑ t ∈ Fintype.piFinset S, ∏ i, stdAddChar (t i * u i)) /
      (Fintype.piFinset S).card = ∏ i, charMean (S i) (u i) := by
  simp only [charMean, prod_div_distrib, prod_univ_sum, Fintype.card_piFinset, Nat.cast_prod]

theorem killed_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) [∀ i, NeZero (p i)] (hp : ∀ i, (p i).Prime)
    (S : ∀ i, Finset (ZMod (p i))) (u : ∀ i, ZMod (p i))
    (hu : ∀ i, u i ≠ 0) (hs : ∀ i, S i = univ ∨ ∃ x, S i = univ.erase x) :
    ‖(∑ t ∈ Fintype.piFinset S, ∏ i, stdAddChar (t i * u i)) /
      ((Fintype.piFinset S).card : ℂ)‖ ≤ 1 / ∏ i, ((p i).totient : ℝ) := by
  rw [factor_mean, norm_prod]
  have ha := Finset.prod_le_prod₀ (s := univ) (fun _ _ => norm_nonneg _) (fun i _ =>
    mean_le (hp i) (S i) (u i) (hu i) (hs i))
  simpa only [prod_div_distrib, prod_const_one] using ha

/-- The exact change of phase on the remaining coordinates. The multiplier
b is c*g reduced modulo D₂, and s*b = r-q.  T is the target fiber. -/
theorem pull (S T : Finset (ZMod N)) (b : (ZMod N)ˣ)
    (r q s x : ZMod N) (hs : s * b.val = r-q)
    (he : ∀ t, t ∈ S ↔ t*b.val ∈ T) (f : ZMod N → ℂ) :
    project S r (fun y => stdAddChar (-(y*q)) * f (y*b.val)) x =
    stdAddChar (-(x*q)) * project T s f (x*b.val) := by
  have eqS : S.image (fun y => y*b.val) = T := by
    ext t
    refine ⟨fun ht => ?_, fun ht => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
      exact (he u).mp hu
    · refine mem_image.mpr ⟨t*↑(b⁻¹), (he _).mpr ?_, ?_⟩ <;> simp [mul_assoc, ht]
  have hin : Set.InjOn (fun y => y*b.val) ↑S := fun _ _ _ _ h => b.mulRight.injective h
  rw [project_formula, project_formula, ← eqS, card_image_of_injOn hin, sum_image hin,
    ← mul_div_assoc, mul_sum]
  refine congrArg (fun z : ℂ => z / S.card) (sum_congr rfl fun t _ => ?_)
  rw [← mul_assoc, ← mul_assoc, ← map_add_eq_mul, ← map_add_eq_mul]
  congr 2
  rw [show (t*b.val-x*b.val)*s = (t-x)*(s*b.val) by ring, hs]
  ring

section Counting
variable {X B J : Type*} [Fintype X] [Fintype B] [Fintype J] [DecidableEq B] [DecidableEq J]

/-- If each phase class has at most mass L, there is exactly one
cost L for replacing the digit sum by the frame sum. -/
theorem count_energy (s : X → B) (w : X → ℝ) (v : B → ℝ) {L : ℝ}
    (h : ∀ b, (∑ x with s x = b, w x) ≤ L) :
    (∑ x, w x * v (s x)^2) ≤ L * ∑ b, v b ^ 2 := by
  rw [← sum_fiberwise univ s, mul_sum]
  refine sum_le_sum fun b _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h b) (sq_nonneg (v b)))
  rw [sum_mul]
  exact sum_le_sum fun x hx => by rw [(mem_filter.mp hx).2]

theorem mult_energy (s : X → B) (v : B → ℝ) {M : ℝ}
    (h : ∀ b, (#{x | s x = b} : ℝ) ≤ M) :
    ∑ x, v (s x) ^ 2 ≤ M * ∑ b, v b ^ 2 := by
  have h' (b : B) : (∑ x with s x = b, (1:ℝ)) ≤ M := by simpa using h b
  simpa only [one_mul] using count_energy s (fun _ => 1) v h'

/-- Sum the inner products of pairs and pieces, charging each multiplicity
once under a square root, as in the last step of Lemma 3.4. -/
theorem paired {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (l : X → B) (r : X → J) (u : B → V) (v : J → V)
    {M U P : ℝ} (hM : 0 ≤ M)
    (hl : ∀ b, (#{x | l x = b} : ℝ) ≤ M)
    (hr : ∀ j, (#{x | r x = j} : ℝ) ≤ M)
    (hu : ∑ b, ‖u b‖^2 ≤ U) (hv : ∑ j, ‖v j‖^2 ≤ P) :
    (∑ x, ‖inner ℂ (u (l x)) (v (r x))‖) ≤ M * √U * √P := by
  have hu' := (mult_energy l (fun b => ‖u b‖) hl).trans (mul_le_mul_of_nonneg_left hu hM)
  have hv' := (mult_energy r (fun j => ‖v j‖) hr).trans (mul_le_mul_of_nonneg_left hv hM)
  refine (sum_le_sum fun x _ => norm_inner_le_norm (𝕜 := ℂ) (u (l x)) (v (r x))).trans ?_
  refine (Real.sum_mul_le_sqrt_mul_sqrt univ (fun x => ‖u (l x)‖)
    (fun x => ‖v (r x)‖)).trans ?_
  refine (mul_le_mul (Real.sqrt_le_sqrt hu') (Real.sqrt_le_sqrt hv')
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
  rw [Real.sqrt_mul hM, Real.sqrt_mul hM, mul_mul_mul_comm, Real.mul_self_sqrt hM, mul_assoc]

omit [Fintype B] in
/-- A set of at most H pieces per conductor gives the required
multiplicity for either projection, whenever the piece fixes its conductor. -/
theorem fiber_control {D : Type*} [DecidableEq D]
    (l : X → B) (d : X → D) (out : B → D) (he : ∀ x, out (l x) = d x)
    {M : ℝ} (h : ∀ i, (#{x | d x = i} : ℝ) ≤ M) :
    ∀ b, (#{x | l x = b} : ℝ) ≤ M := by
  intro b
  apply le_trans _ (h (out b))
  apply Nat.cast_le.mpr
  refine card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [← he, (mem_filter.mp hx).2]
end Counting

/-- Phase averaging of (3.7) with the exact constant D/h. -/
theorem phase_average {X : Type*} [Fintype X] (s : X → ZMod N) (w : X → ℝ) {L : ℝ}
    (h : ∀ b, (∑ x with s x = b, w x) ≤ L)
    (S : Finset (ZMod N)) (hn : S.Nonempty) (f : ZMod N → ℂ) :
    (∑ a, w a * ∑ t ∈ S, ‖project S (s a) f t‖ ^ 2) ≤
      L * ((N:ℝ) / S.card * ∑ t ∈ S, ‖f t‖ ^ 2) := by
  rw [← frame S hn]
  have eq (b : ZMod N) : 0 ≤ ∑ t ∈ S, ‖project S b f t‖ ^ 2 := by positivity
  rw [← sum_fiberwise univ s, mul_sum]
  refine sum_le_sum fun b _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h b) (eq b))
  rw [sum_mul]
  exact sum_le_sum fun x hx => by rw [(mem_filter.mp hx).2]

theorem phase_injective (a b s r : ZMod N) (hr : IsUnit (1-r))
    (hsa : s*a=1-r) (hsb : s*b=1-r) : a = b := by
  have h : IsUnit s := isUnit_of_mul_isUnit_left (hsa.symm ▸ hr : IsUnit (s*a))
  exact h.mul_left_cancel (hsa.trans hsb.symm)

omit [NeZero N] in
theorem local_change (a g u r : ZMod N) (h : u*g=a)
    (s : ZMod N) (hs : s * a = 1-r) : s * ((-u)*g) = r-1 := by
  rw [neg_mul, h, mul_neg, hs]
  ring

theorem distinct_change (u v s : ZMod N)
    (h : s * v = u) (hsub : IsUnit (u-v)) :
    s*(-v) = -u ∧ IsUnit (s-1) := by
  refine ⟨by rw [mul_neg, h], ?_⟩
  exact isUnit_of_mul_isUnit_left (show IsUnit ((s-1)*v) by rw [sub_mul, h, one_mul]; exact hsub)

section Moments
variable {M : ℕ} [NeZero M]

theorem character_orth {x : ZMod M} (hx : IsUnit x) (y : ZMod M) :
    ∑ χ : DirichletCharacter ℂ M, conj (χ x) * χ y =
    if x = y then (M.totient : ℂ) else 0 := by
  have h (χ : DirichletCharacter ℂ M) : conj (χ x) = χ x⁻¹ := by
    rw [← Complex.star_def, MulChar.star_apply', MulChar.inv_apply]
    obtain ⟨u, rfl⟩ := hx
    rw [Ring.inverse_unit, ZMod.inv_coe_unit]
  simp_rw [h]
  exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hx y

/-- Orthogonality turns the second moment into a sum over matching
products. The weights may include any complex twist. -/
theorem product_pairs {X : Type*} [Fintype X] (v : X → ZMod M)
    (hv : ∀ x, IsUnit (v x)) (c : X → ℂ) :
    (∑ χ : DirichletCharacter ℂ M, ‖∑ x, c x * χ (v x)‖ ^ 2 : ℝ) =
      (∑ x, ∑ y with v x = v y, (M.totient : ℂ) * (conj (c x) * c y)).re := by
  have hi (z : ℂ) : ‖z‖^2 = (conj z * z).re := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [hi, ← Complex.re_sum, map_sum, map_mul, sum_mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  have ha (χ : DirichletCharacter ℂ M) :
      conj (c x) * conj (χ (v x)) * (c y * χ (v y)) =
      (conj (χ (v x)) * χ (v y)) * (conj (c x) * c y) := by ring
  simp_rw [ha, ← sum_mul, character_orth (hv x) (v y), ite_mul, zero_mul]

theorem pairs_bound {X : Type*} [Fintype X] (v : X → ZMod M)
    (hv : ∀ x, IsUnit (v x)) (c : X → ℂ) {W B : ℝ}
    (hc : ∀ x, ‖c x‖ ≤ W)
    (hb : ∀ x, (#{y | v x = v y} : ℝ) ≤ B) :
    (∑ χ : DirichletCharacter ℂ M, ‖∑ x, c x * χ (v x)‖ ^ 2) ≤
        (Fintype.card X : ℝ) * (B * (M * W^2)) := by
  rw [product_pairs v hv c, Complex.re_sum]
  have hb' (x : X) :
      (∑ y with v x = v y, (M.totient : ℂ) * (conj (c x) * c y)).re ≤
      B * (M * W^2) := by
    rw [Complex.re_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb x) (by positivity : 0 ≤ M * W^2))
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun y _ => (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_natCast, norm_mul, Complex.norm_conj, pow_two]
    have hW := (norm_nonneg _).trans (hc x)
    exact mul_le_mul (Nat.cast_le.mpr (Nat.totient_le _))
      (mul_le_mul (hc x) (hc y) (norm_nonneg _) hW) (by positivity) (by positivity)
  simpa only [sum_const, card_univ, nsmul_eq_mul] using sum_le_sum (s := univ) (fun x _ => hb' x)

/-- Count candidate products by quotient and residue. T bounds the
number of factorizations of any single integer in the input alphabet. -/
theorem product_multiplicity {X : Type*} [Fintype X] (v : X → ℕ)
    {B T : ℕ} (hv : ∀ x, v x ≤ B) (ht : ∀ w, #{x | v x = w} ≤ T)
    (M : ℕ) [NeZero M] (a : ZMod M) :
    #{x | a = (v x : ZMod M)} ≤ (B/M + 1)*T := by
  let S := (univ : Finset X).filter fun x => a = (v x : ZMod M)
  let f := fun x => v x / M
  have hh (x : X) (_hx : x ∈ S) : f x ∈ range (B/M+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hv x)))
  have he (i : ℕ) : #(S.filter fun x => f x = i) ≤ T := by
    refine le_trans (card_le_card ?_) (ht (a.val + M*i))
    intro x hx
    obtain ⟨hs,hq⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [(mem_filter.mp hs).2, ZMod.val_natCast, ← hq]
    exact (Nat.mod_add_div _ _).symm
  have hc := sum_fiberwise_of_maps_to (g := f) (s := S) (t := range (B/M+1)) hh
    (fun _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at hc
  change S.card ≤ _
  rw [← hc]
  simpa using (sum_le_sum (s := range (B/M+1)) fun i _ => he i)

/-- The finite form of the coset moment inequality (3.4). Arbitrary
weights include the translating character of the larger modulus. -/
theorem moment {X : Type*} [Fintype X] (v : X → ℕ) (c : X → ℂ) (r : ℕ)
    {Z T : ℕ} {W : ℝ}
    (hz : ∀ x, v x ≤ Z) (hv : ∀ x, IsUnit (v x : ZMod M)) (hc : ∀ x, ‖c x‖ ≤ W)
    (ht : ∀ w, #{x : Fin r → X | (∏ i, v (x i)) = w} ≤ T) :
    (∑ χ : DirichletCharacter ℂ M, ‖∑ x, c x * χ (v x)‖ ^ (2*r)) ≤
        (Fintype.card X : ℝ)^r * (((Z^r/M+1)*T : ℕ) * ((M : ℝ) * (W^r)^2)) := by
  let f (x : Fin r → X) : ℕ := ∏ i, v (x i)
  let g (x : Fin r → X) : ℂ := ∏ i, c (x i)
  have hb (x : Fin r → X) : f x ≤ Z^r := by
    simpa [f] using prod_le_prod (s := univ) (fun i _ => hz (x i))
  have hg (x : Fin r → X) : ‖g x‖ ≤ W^r := by
    unfold g
    rw [norm_prod]
    simpa using prod_le_prod₀ (s := univ) (fun i _ => norm_nonneg _) (fun i _ => hc (x i))
  have hu (x : Fin r → X) : IsUnit (f x : ZMod M) := by
    unfold f
    rw [Nat.cast_prod]
    exact IsUnit.prod_univ_iff.mpr fun i => hv (x i)
  have hm (x : Fin r → X) : (#{y | (f x : ZMod M) = ↑(f y)} : ℝ) ≤
      (((Z^r/M+1)*T : ℕ) : ℝ) :=
    Nat.cast_le.mpr (product_multiplicity f hb ht M (f x))
  have hr := pairs_bound _ hu g hg hm
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hr
  refine le_trans (le_of_eq ?_) hr
  refine sum_congr rfl fun χ _ => ?_
  rw [Nat.mul_comm 2 r, pow_mul, ← norm_pow, Fintype.sum_pow]
  simp only [prod_mul_distrib, f, g, Nat.cast_prod, map_prod]
end Moments

section UnitReduction
variable {m d : ℕ} [NeZero m] [NeZero d]

/-- Surjective reduction of units pushes forward the uniform measure.
Averaging over translations avoids choosing representatives of the kernel. -/
theorem uniform_units (h : d ∣ m) (f : (ZMod d)ˣ → ℂ) :
    (∑ a : (ZMod m)ˣ, f (unitsMap h a)) / (m.totient : ℂ) =
      (∑ b : (ZMod d)ˣ, f b) / (d.totient : ℂ) := by
  have hu (b : (ZMod d)ˣ) :
      ∑ a : (ZMod m)ˣ, f (b * unitsMap h a) =
        ∑ a : (ZMod m)ˣ, f (unitsMap h a) := by
    obtain ⟨v,rfl⟩ := unitsMap_surjective h b
    exact Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun a => by
      rw [show Equiv.mulLeft v a = v*a from rfl, map_mul]
  have hl (a : (ZMod m)ˣ) :
      ∑ b : (ZMod d)ˣ, f (b * unitsMap h a) = ∑ b : (ZMod d)ˣ, f b :=
    Fintype.sum_equiv (Equiv.mulRight (unitsMap h a)) _ _ fun _ => rfl
  have hm : (m.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  have hd : (d.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  rw [div_eq_div_iff hm hd]
  have hh := sum_comm (s := (univ : Finset (ZMod d)ˣ)) (t := (univ : Finset (ZMod m)ˣ))
    (f := fun b a => f (b * unitsMap h a))
  simp only [hu, hl, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul] at hh
  rw [mul_comm, mul_comm _ (m.totient : ℂ)]
  exact hh

omit [NeZero d] in
/-- A kernel translation forces vanishing unless χ factors through d. -/
theorem kernel_vanish (h : d ∣ m) (χ : DirichletCharacter ℂ m)
    (hχ : ¬χ.FactorsThrough d) (f : (ZMod d)ˣ → ℂ) :
    ∑ x : (ZMod m)ˣ, f (unitsMap h x) * χ x = 0 := by
  have hker := mt (DirichletCharacter.factorsThrough_iff_ker_unitsMap h).mpr hχ
  obtain ⟨u, hu, hu'⟩ := Set.not_subset.mp hker
  have h0 := MonoidHom.mem_ker.mp hu
  have h1 : χ u ≠ 1 := by
    intro hh
    apply hu'
    exact MonoidHom.mem_ker.mpr (Units.ext hh)
  apply eq_zero_of_mul_eq_self_left h1
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun x => ?_
  rw [show Equiv.mulLeft u x = u*x from rfl, map_mul, h0, one_mul, Units.val_mul, map_mul]
  ring

/-- Normalized Gauss entry on all lifts. The frequency is a unit
at the additive conductor d. -/
theorem kernel_bound (h : d ∣ m) (χ : DirichletCharacter ℂ m)
    (r : (ZMod d)ˣ) :
    ‖(∑ x : (ZMod m)ˣ, stdAddChar ((unitsMap h x).val*r.val) * χ x) /
      (m.totient : ℂ)‖ ≤ √(d : ℝ) / d.totient := by
  by_cases hx : χ.FactorsThrough d
  · obtain ⟨_,ψ,rfl⟩ := hx
    have ht (x : (ZMod m)ˣ) : DirichletCharacter.changeLevel h ψ x = ψ (unitsMap h x) := by
      exact congrArg Units.val (DFunLike.congr_fun (DirichletCharacter.changeLevel_toUnitHom ψ h) x)
    simp only [ht]
    let f (x : (ZMod d)ˣ) := stdAddChar (x.val*r.val) * ψ x
    have he : (∑ x, f x) = ∑ x : ZMod d, stdAddChar (x*r.val) * ψ x := by
      refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ fun x => rfl
      intro x hx
      rw [ψ.map_nonunit (show ¬IsUnit x from hx), mul_zero]
    rw [uniform_units h f, he, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right ((Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg d)).mpr
      (gauss_bound ψ r)) (Nat.cast_nonneg _)
  · rw [kernel_vanish h χ hx (fun t => stdAddChar (t.val*r.val)), zero_div, norm_zero]
    positivity

end UnitReduction

section KernelSum
variable {m g l : ℕ} [NeZero m]

/-- Exact additive conductor for x ↦ e(x*u/g) at modulus m = g*l. -/
theorem shift_identity (hm : m = g*l) (u : ℕ)
    (h : g / Nat.gcd g u ∣ m) [NeZero (g / Nat.gcd g u)] (x : (ZMod m)ˣ) :
    stdAddChar (x.val * ((l*u : ℕ) : ZMod m)) =
    stdAddChar ((unitsMap h x).val * ((u / Nat.gcd g u : ℕ) : ZMod (g / Nat.gcd g u))) := by
  rw [unitsMap_val, ← natCast_val, ← Nat.cast_mul, ← natCast_zmod_val x.val, ← Nat.cast_mul,
    stdAddChar_apply, stdAddChar_apply, toCircle_natCast, toCircle_natCast]
  congr 1
  have h1 : (l*u) * (g / Nat.gcd g u) = (u / Nat.gcd g u) * m := by
    calc
      _ = (l * (u/Nat.gcd g u)) * (Nat.gcd g u * (g / Nat.gcd g u)) := by
        rw [← mul_assoc, mul_assoc l (u / Nat.gcd g u) (Nat.gcd g u), Nat.div_mul_cancel (Nat.gcd_dvd_right g u)]
      _ = _ := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left g u), hm]; ring
  have h2 := congrArg (Nat.cast : ℕ → ℂ) h1
  simp only [Nat.cast_mul] at h2 ⊢
  rw [div_eq_div_iff (by exact_mod_cast NeZero.ne m)
    (by exact_mod_cast NeZero.ne (g / Nat.gcd g u))]
  simp only [natCast_zmod_val, mul_assoc, h2]

def entry (χ : DirichletCharacter ℂ m) (l u : ℕ) : ℂ :=
  (∑ x : (ZMod m)ˣ, stdAddChar (x.val * ((l*u : ℕ) : ZMod m)) * χ x) / (m.totient : ℂ)

theorem single_entry (hm : m = g*l) (hg : 0 < g)
    (χ : DirichletCharacter ℂ m) (u : ℕ) :
    ‖entry χ l u‖ ≤ √((g / Nat.gcd g u : ℕ) : ℝ) / (g / Nat.gcd g u).totient ∧
    (¬χ.FactorsThrough g → entry χ l u = 0) := by
  have h0 := Nat.gcd_pos_of_pos_left u hg
  have h1 := Nat.gcd_dvd_left g u
  let _ : NeZero (g / Nat.gcd g u) :=
    ⟨(Nat.div_pos (Nat.le_of_dvd hg h1) h0).ne'⟩
  have h2 : g ∣ m := hm ▸ Nat.dvd_mul_right _ _
  have h := (Nat.div_dvd_of_dvd h1).trans h2
  have hr : IsUnit (↑(u / Nat.gcd g u) : ZMod (g / Nat.gcd g u)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_div_gcd_div_gcd h0).symm
  unfold entry
  simp_rw [shift_identity hm u h]
  refine ⟨kernel_bound h χ hr.unit, fun hf => ?_⟩
  have he : ¬χ.FactorsThrough (g / Nat.gcd g u) := by
    intro hh
    exact hf (DirichletCharacter.FactorsThrough.mono χ hh (Nat.div_dvd_of_dvd h1) h2)
  rw [kernel_vanish h χ he (fun t => stdAddChar (t.val * ((u / Nat.gcd g u : ℕ) : ZMod (g / Nat.gcd g u)))), zero_div]

theorem sum_entries (hm : m = g*l) (hg : 0 < g)
    (χ : DirichletCharacter ℂ m) :
    (∑ u ∈ range g, ‖entry χ l u‖) ≤ g.divisors.card * √(g:ℝ) := by
  have hdiv (u : ℕ) (_hu : u ∈ range g) : Nat.gcd g u ∈ g.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hg.ne'⟩
  rw [← sum_fiberwise_of_maps_to (g := Nat.gcd g) hdiv]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hd => ?_
  have hd' := (Nat.mem_divisors.mp hd).1
  refine (sum_le_card_nsmul _ _ (√((g/d:ℕ) : ℝ) / (g/d).totient) ?_).trans ?_
  · intro u hu
    have h := (single_entry hm hg χ u).1
    rwa [(mem_filter.mp hu).2] at h
  · have ht : ((g/d).totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.div_pos (Nat.le_of_dvd hg hd')
        (Nat.pos_of_dvd_of_pos hd' hg))).ne'
    rw [← Nat.totient_div_of_dvd hd', nsmul_eq_mul, mul_div_cancel₀ _ ht]
    exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.div_le_self _ _))
end KernelSum

section KernelAverage

variable {m g l : ℕ} [NeZero m] [NeZero l]

theorem kernel_size (h : l ∣ m) (hm : m = g*l) :
    g.totient ≤ Nat.card (unitsMap h).ker := by
  have hK := Subgroup.card_ker_mul_card_of_surjective (unitsMap_surjective h)
  rw [Nat.card_eq_fintype_card (α := (ZMod m)ˣ),
    Nat.card_eq_fintype_card (α := (ZMod l)ˣ), card_units_eq_totient,
    card_units_eq_totient] at hK
  apply Nat.le_of_mul_le_mul_right _ (Nat.totient_pos.mpr (NeZero.pos l))
  rw [hK, hm]
  exact Nat.totient_super_multiplicative _ _

def kernelIndex (h : l ∣ m) (t : (unitsMap h).ker) : ℕ :=
  (t.val.val-1).val / l

theorem kernel_param (h : l ∣ m) (hm : m = g*l) (t : (unitsMap h).ker) :
    kernelIndex h t < g ∧ (t.val.val-1 : ZMod m) = ↑(l * kernelIndex h t) := by
  have ht : unitsMap h t.val = 1 := MonoidHom.mem_ker.mp t.property
  have hd : l ∣ (t.val.val-1).val := by
    rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_val, ← ZMod.castHom_apply (h := h) (R := ZMod l)]
    simp only [map_sub, map_one]
    have he := congrArg Units.val ht
    simpa only [unitsMap_val, Units.val_one, castHom_apply, sub_eq_zero] using he
  refine ⟨(Nat.div_lt_iff_lt_mul (NeZero.pos l)).mpr
    (by rw [← hm]; exact ZMod.val_lt _), ?_⟩
  rw [kernelIndex, Nat.mul_div_cancel' hd, natCast_zmod_val]

theorem kernel_injection (h : l ∣ m) (hm : m = g*l) :
    Function.Injective (kernelIndex h) := by
  intro a b he
  apply Subtype.ext
  apply Units.ext
  apply sub_left_inj (a := (1 : ZMod m)) |>.mp
  rw [(kernel_param h hm a).2, (kernel_param h hm b).2, he]

/-- Sum the normalized character entries over the actual kernel,
including an arbitrary phase of norm at most one at each translate. -/
theorem kernel_average (h : l ∣ m) (hm : m = g*l) (hg : 0 < g)
    (χ : DirichletCharacter ℂ m) (w : (unitsMap h).ker → ℂ)
    (hw : ∀ t, ‖w t‖ ≤ 1) :
    ‖(∑ t, w t * entry χ l (kernelIndex h t)) / (Nat.card (unitsMap h).ker : ℂ)‖ ≤
      (g.divisors.card : ℝ) * √(g : ℝ) / g.totient := by
  have he := kernel_size h hm
  have hp : (0:ℝ) < g.totient := by exact_mod_cast Nat.totient_pos.mpr hg
  rw [norm_div, Complex.norm_natCast]
  refine div_le_div₀ (by positivity) ?_ hp (Nat.cast_le.mpr he)
  refine (norm_sum_le _ _).trans (le_trans ?_ (sum_entries hm hg χ))
  refine sum_le_sum_of_injOn (kernelIndex h) (kernel_injection h hm).injOn ?_ ?_ ?_
  · intro i hi
    obtain ⟨t, _, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (kernel_param h hm t).1
  · intro t _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw t)
  · exact fun _ _ _ => norm_nonneg _
end KernelAverage

section Conjugated
variable {m g l : ℕ} [NeZero m] [NeZero l]

/-- Matrix entry of the lift projection conjugated by x ↦ e(-x/m),
between the two characters in the unit basis. -/
def matrixEntry (h : l ∣ m) (χ ψ : DirichletCharacter ℂ m) : ℂ :=
  (∑ x : (ZMod m)ˣ, conj (ψ x.val) * stdAddChar (-x.val) *
    ((∑ t : (unitsMap h).ker,
      stdAddChar ((t.val*x).val) * χ (t.val*x).val) /
        (Nat.card (unitsMap h).ker : ℂ))) / (m.totient : ℂ)

theorem matrixEntry_eq (h : l ∣ m) (hm : m = g*l) (χ ψ : DirichletCharacter ℂ m) :
    matrixEntry h χ ψ =
    (∑ t : (unitsMap h).ker, χ t.val.val * entry (χ*ψ⁻¹) l (kernelIndex h t)) /
      (Nat.card (unitsMap h).ker : ℂ) := by
  unfold matrixEntry entry
  simp only [← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm, div_right_comm]
  congr 2
  refine sum_congr rfl fun t _ => sum_congr rfl fun x _ => ?_
  have hx : -(x.val) + (t.val*x).val = x.val * ((l * kernelIndex h t : ℕ) : ZMod m) := by
    rw [← (kernel_param h hm t).2, Units.val_mul]
    ring
  rw [Units.val_mul] at hx
  rw [Units.val_mul, map_mul χ, MulChar.mul_apply,
    ← MulChar.star_apply', Complex.star_def, ← hx, map_add_eq_mul]
  ring

theorem matrix_bound (h : l ∣ m) (hm : m = g*l) (hg : 0 < g)
    (χ ψ : DirichletCharacter ℂ m) :
    ‖matrixEntry h χ ψ‖ ≤ (g.divisors.card : ℝ) * √(g : ℝ) / g.totient := by
  rw [matrixEntry_eq h hm]
  exact kernel_average h hm hg (χ*ψ⁻¹) _ fun t => (χ.unit_norm_eq_one t.val).le

theorem matrix_vanish (h : l ∣ m) (hm : m = g*l) (hg : 0 < g)
    (χ ψ : DirichletCharacter ℂ m) (hne : ¬(χ * ψ⁻¹).FactorsThrough g) :
    matrixEntry h χ ψ = 0 := by
  rw [matrixEntry_eq h hm, sum_eq_zero, zero_div]
  exact fun t _ => mul_eq_zero_of_right _ ((single_entry hm hg _ _).2 hne)

end Conjugated

section Schur

/-- Finite Schur test from row and column bounds. -/
theorem schur {X Y : Type*} (A : Finset X) (B : Finset Y)
    (K : X → Y → ℂ) (f : Y → ℂ) (R C : ℝ)
    (hR : 0 ≤ R)
    (hr : ∀ x ∈ A, ∑ y ∈ B, ‖K x y‖ ≤ R)
    (hc : ∀ y ∈ B, ∑ x ∈ A, ‖K x y‖ ≤ C) :
    (∑ x ∈ A, ‖∑ y ∈ B, K x y * f y‖^2) ≤
      R*C*∑ y ∈ B, ‖f y‖^2 := by
  have ha (x : X) (hx : x ∈ A) : ‖∑ y ∈ B, K x y * f y‖^2 ≤
      R * ∑ y ∈ B, ‖K x y‖ * ‖f y‖^2 := by
    have h := sum_mul_sq_le_sq_mul_sq B (fun y => √‖K x y‖)
      (fun y => √‖K x y‖ * ‖f y‖)
    simp only [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _), mul_pow,
      Real.sq_sqrt (norm_nonneg _)] at h
    have hh : ‖∑ y ∈ B, K x y * f y‖ ≤ ∑ y ∈ B, ‖K x y‖ * ‖f y‖ :=
      (norm_sum_le _ _).trans (by simp)
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
      (h.trans (mul_le_mul_of_nonneg_right (hr x hx) (by positivity)))
  refine (sum_le_sum ha).trans ?_
  rw [← mul_sum, sum_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hR
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hc y hy) (sq_nonneg _)

end Schur

section Exceptional
variable {m g : ℕ} [NeZero m] [NeZero g]

def spectrum {X : Type*} [Fintype X] (v : X → ℕ) (c : X → ℂ)
    (χ : DirichletCharacter ℂ m) :=
  ∑ x, c x * χ (v x)

omit [NeZero m] [NeZero g] in
theorem translate {X : Type*} [Fintype X] (v : X → ℕ) (c : X → ℂ)
    (hv : ∀ x, (v x).Coprime m) (h : g ∣ m)
    (ψ : DirichletCharacter ℂ m) (χ : DirichletCharacter ℂ g) :
    spectrum v c (DirichletCharacter.changeLevel h χ * ψ) =
      ∑ x, (c x * ψ (v x)) * χ (v x) := by
  refine sum_congr rfl fun x _ => ?_
  have he (u : (ZMod m)ˣ) : DirichletCharacter.changeLevel h χ u = χ (unitsMap h u) :=
    congrArg Units.val (DFunLike.congr_fun (DirichletCharacter.changeLevel_toUnitHom χ h) u)
  have he' : DirichletCharacter.changeLevel h χ ↑(v x) = χ ↑(v x) := by
    have hu := he (unitOfCoprime (v x) (hv x))
    rw [unitsMap_val] at hu
    change DirichletCharacter.changeLevel h χ ↑(v x) = χ (ZMod.cast (↑(v x) : ZMod m)) at hu
    rwa [cast_natCast h] at hu
  rw [MulChar.mul_apply, he']
  ring

omit [NeZero m] in
/-- Coset counting in the exceptional set of Lemma 3.1 for an arbitrary
finite digit alphabet and threshold. No asymptotic estimate on τᵣ enters. -/
theorem exceptional {X : Type*} [Fintype X] (v : X → ℕ) (c : X → ℂ) (r : ℕ)
    {Z T : ℕ} {W t : ℝ} (ht : 0 < t) (hz : ∀ x, v x ≤ Z)
    (hv : ∀ x, (v x).Coprime m) (hc : ∀ x, ‖c x‖ ≤ W)
    (hf : ∀ w, #{x : Fin r → X | (∏ i, v (x i)) = w} ≤ T)
    (h : g ∣ m) (ψ : DirichletCharacter ℂ m) (U : Finset (DirichletCharacter ℂ m))
    (he : ∀ χ ∈ U, t ≤ ‖spectrum v c χ‖)
    (hu : ∀ χ ∈ U, (ψ * χ⁻¹).FactorsThrough g) :
    (U.card : ℝ) ≤ (Fintype.card X : ℝ)^r *
      (((Z^r/g+1)*T : ℕ) * ((g : ℝ) * (W^r)^2)) / t^(2*r) := by
  classical
  let a := fun χ : DirichletCharacter ℂ g => DirichletCharacter.changeLevel h χ * ψ
  let S := univ.filter (fun χ => t ≤ ‖spectrum v c (a χ)‖)
  have hs : U ⊆ S.image a := by
    intro χ hχ
    obtain ⟨_,ρ,hρ⟩ := hu χ hχ
    have ha : a ρ⁻¹ = χ := by
      unfold a
      rw [map_inv, ← hρ, mul_inv_rev, inv_inv, inv_mul_cancel_right]
    exact mem_image.mpr ⟨ρ⁻¹, mem_filter.mpr ⟨mem_univ _, by rw [ha]; exact he χ hχ⟩, ha⟩
  have hcard : (U.card : ℝ) ≤ S.card := Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)
  have hb : ∀ x, ‖c x * ψ (v x)‖ ≤ W := by
    intro x
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans (hc x)
  have hv' : ∀ x, IsUnit (↑(v x) : ZMod g) :=
    fun x => (ZMod.isUnit_iff_coprime _ _).mpr ((hv x).of_dvd_right h)
  refine hcard.trans ((le_div_iff₀ (by positivity : 0 < t^(2*r))).mpr ?_)
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (moment v _ r hz hv' hb hf)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => by positivity))
  refine sum_le_sum fun χ hχ => ?_
  rw [← translate v c hv h ψ χ]
  exact pow_le_pow_left₀ ht.le (mem_filter.mp hχ).2 _
end Exceptional

section Multiplicity

/-- Place e labelled prime copies into r ordered factors. For each possible
valuation vector this procedure has a right inverse. -/
theorem encode_split (r e : ℕ) (b : Fin r → ℕ) (he : ∑ i, b i = e) :
    ∃ f : Fin e → Fin r, ∀ i, (∑ a, if f a = i then (1 : ℕ) else 0) = b i := by
  have h : Fintype.card (Fin e) = Fintype.card (Σ i, Fin (b i)) := by
    simp [Fintype.card_sigma, he]
  let u := Fintype.equivOfCardEq h
  refine ⟨fun a => (u a).1, fun i => ?_⟩
  rw [Fintype.sum_equiv u _ (fun a => if a.1 = i then (1:ℕ) else 0) (fun a => rfl)]
  rw [Fintype.sum_sigma]
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- Small primes use separate bounded exponents. Large prime copies are
assigned to factor indices, with one row of assignments for each prime. -/
theorem multiplicity {X : Type*} [Fintype X] (v : X → ℕ)
    (hv : Function.Injective v) (hp : ∀ x, 0 < v x)
    (r Z K P A : ℕ) (hr : 0 < r) (hz : ∀ x, v x ≤ Z) (hk : Z ≤ 2^K)
    (ha : ∀ x, ∑ p ∈ Ioc P Z, (v x).factorization p ≤ A) (w : ℕ) :
    #{x : Fin r → X | (∏ i, v (x i)) = w} ≤ (K+1)^(r*P) * r^(r*A) := by
  classical
  let S := (univ : Finset (Fin r → X)).filter (fun x => (∏ i, v (x i)) = w)
  by_cases hS : S.Nonempty
  · let D := Ioc P Z
    have he (x : S) (p : ℕ) : (∑ i, (v (x.val i)).factorization p) = w.factorization p := by
      rw [← (mem_filter.mp x.property).2]
      exact (Nat.factorization_prod_apply (fun i _ => (hp (x.val i)).ne')).symm
    have low (x : X) (p : ℕ) : (v x).factorization p < K+1 := by
      by_cases h : p.Prime
      · exact Nat.lt_succ_of_le (Nat.factorization_le_of_le_pow
          ((hz x).trans (hk.trans (Nat.pow_le_pow_left h.two_le K))))
      · simp [Nat.factorization_eq_zero_of_not_prime _ h]
    have ex (x : S) (p : D) := encode_split r _ _ (he x p.val)
    choose f hf using ex
    let F (x : S) : ((Fin r → Ioc 0 P → Fin (K+1)) × (∀ p : D, Fin (w.factorization p) → Fin r)) :=
      (fun i p => ⟨_, low (x.val i) p.val⟩, f x)
    have hin : Function.Injective F := by
      intro x y hxy
      have h1 := congrArg Prod.fst hxy
      have h2 := congrArg Prod.snd hxy
      apply Subtype.ext
      funext i
      apply hv
      refine Nat.eq_of_factorization_eq' (hp _).ne' (hp _).ne' ?_
      ext p
      by_cases h0 : p = 0
      · simp [h0]
      by_cases hs : p ≤ P
      · let t : Ioc 0 P := ⟨p, mem_Ioc.mpr ⟨Nat.pos_of_ne_zero h0,hs⟩⟩
        exact congrArg Fin.val (congrFun (congrFun h1 i) t)
      by_cases hb : p ≤ Z
      · let t : D := ⟨p, mem_Ioc.mpr ⟨Nat.lt_of_not_ge hs,hb⟩⟩
        have hh : f x t = f y t := congrFun h2 t
        exact (hf x t i).symm.trans (by rw [hh, hf y t i])
      · have ht : Z < p := Nat.lt_of_not_ge hb
        rw [Nat.factorization_eq_zero_of_lt ((hz _).trans_lt ht),
          Nat.factorization_eq_zero_of_lt ((hz _).trans_lt ht)]
    obtain ⟨x,hx⟩ := hS
    have H : (∑ p : D, w.factorization p) ≤ r * A := by
      simp_rw [← he ⟨x,hx⟩]
      rw [sum_comm]
      refine le_trans (sum_le_card_nsmul _ _ A ?_) ?_
      · intro i _
        rw [sum_coe_sort]
        exact ha (x i)
      · simp
    have H' := Fintype.card_le_of_injective F hin
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Nat.card_Ioc, Nat.sub_zero, Fintype.card_pi, prod_pow_eq_pow_sum] at H'
    refine H'.trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hr H))
    rw [← pow_mul, Nat.mul_comm P]
  · change S.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hS]
    simp
end Multiplicity

section ActualProjection
variable {m g l : ℕ} [NeZero m] [NeZero l] [NeZero g]

/-- The actual projection at conductor m, for D = g and m/D = l.
Here the phase parameter r is any natural representative. -/
def fiberProj (h : l ∣ m) (r : ℕ) (f : (ZMod m)ˣ → ℂ) (x : (ZMod m)ˣ) :=
  (∑ t : (unitsMap h).ker, stdAddChar ((↑r : ZMod m) * ((t.val*x).val-x.val)) *
        f (t.val*x)) / (Nat.card (unitsMap h).ker : ℂ)

theorem phase_reduce (h : l ∣ m) (hm : m = g*l) (t : (unitsMap h).ker)
    (x : (ZMod m)ˣ) (r : ℕ) :
    stdAddChar ((↑r : ZMod m) * ((t.val*x).val-x.val)) =
    stdAddChar (((↑(kernelIndex h t) : ZMod g) * (x.val.cast : ZMod g)) * (r : ZMod g)) := by
  have hx : ((t.val*x).val - x.val) = ((l*kernelIndex h t : ℕ) : ZMod m)*x.val := by
    rw [Units.val_mul, ← (kernel_param h hm t).2, sub_mul, one_mul]
  rw [hx, ← ZMod.natCast_val x.val, ← Nat.cast_mul, ← Nat.cast_mul,
    ← natCast_zmod_val x.val, ← Nat.cast_mul, ← Nat.cast_mul, stdAddChar_apply,
    stdAddChar_apply, toCircle_natCast, toCircle_natCast]
  congr 1
  simp only [Nat.cast_mul, natCast_zmod_val]
  rw [div_eq_div_iff (by exact_mod_cast NeZero.ne m) (by exact_mod_cast NeZero.ne g)]
  rw [show (m:ℂ) = (g:ℂ)*l by exact_mod_cast hm]
  ring

theorem parseval_injection {X : Type*} [Fintype X] (f : X → ℂ)
    (u : X → ZMod g) (hu : Function.Injective u) :
    (∑ r : ZMod g, ‖∑ t : X, stdAddChar (u t*r) * f t‖ ^ 2) =
       g * ∑ t, ‖f t‖^2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, map_mul,
    ← AddChar.map_neg_eq_conj, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  have aux (y : X) (r : ZMod g) :
      stdAddChar (u x*r) * f x * (stdAddChar (-(u y*r)) * conj (f y)) =
      stdAddChar ((u x-u y)*r) * (f x * conj (f y)) := by
    rw [mul_mul_mul_comm, ← map_add_eq_mul, sub_mul, sub_eq_add_neg]
  simp_rw [aux, ← sum_mul, orth, sub_eq_zero, hu.eq_iff]
  simp [ite_mul]

omit [NeZero g] in
theorem kernel_index_mod (h : l ∣ m) (hm : m = g*l) (x : (ZMod m)ˣ) :
    Function.Injective (fun t : (unitsMap h).ker =>
      (↑(kernelIndex h t) : ZMod g) * (x.val.cast : ZMod g)) := by
  have hgm : g ∣ m := hm ▸ Nat.dvd_mul_right _ _
  have hx : IsUnit (x.val.cast : ZMod g) := by
    rw [← unitsMap_val hgm]
    exact Units.isUnit _
  intro t u he
  have ha := congrArg ZMod.val (hx.mul_right_cancel he)
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (kernel_param h hm t).1,
    Nat.mod_eq_of_lt (kernel_param h hm u).1] at ha
  exact kernel_injection h hm ha

/-- Exact identity (3.5) on (ℤ/mℤ)ˣ with no fiber hypotheses, valid
also at non-squarefree D. -/
theorem unit_frame (h : l ∣ m) (hm : m = g*l) (f : (ZMod m)ˣ → ℂ) :
    (∑ r : ZMod g, ∑ x : (ZMod m)ˣ, ‖fiberProj h r.val f x‖^2) =
      (g:ℝ) / (Nat.card (unitsMap h).ker : ℝ) * ∑ x, ‖f x‖^2 := by
  rw [sum_comm]
  have ht (x : (ZMod m)ˣ) :
      ∑ r : ZMod g, ‖fiberProj h r.val f x‖^2 =
      (g:ℝ) * (∑ t : (unitsMap h).ker, ‖f (t.val*x)‖^2) /
        (Nat.card (unitsMap h).ker : ℝ)^2 := by
    simp only [fiberProj, phase_reduce h hm, ZMod.natCast_zmod_val,
      norm_div, Complex.norm_natCast, div_pow, ← sum_div]
    rw [parseval_injection _ _ (kernel_index_mod h hm x)]
  simp only [ht, ← sum_div, ← mul_sum]
  rw [sum_comm]
  have hi (t : (unitsMap h).ker) :
      (∑ x : (ZMod m)ˣ, ‖f (t.val*x)‖^2) = ∑ x, ‖f x‖^2 :=
    Fintype.sum_equiv (Equiv.mulLeft t.val) _ _ fun _ => rfl
  have hp : (Nat.card (unitsMap h).ker : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.card_pos (α := (unitsMap h).ker)).ne'
  simp only [hi, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  field_simp
end ActualProjection

end
end PierceResidues.Fourier
