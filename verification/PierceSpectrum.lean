module

public import PierceProjection

/-!
# Exceptional characters of a lifted vector

This section connects the two finite matrix estimates of Lemma 3.1 to
multiplicative Fourier coefficients on the unit groups. The scalar product
on each unit group is divided by its cardinality.
-/

@[expose] public section

namespace PierceResidues.Fourier

open Finset ZMod AddChar
open scoped ComplexConjugate
noncomputable section

variable {m l g : ℕ} [NeZero m] [NeZero l]

/-- Normalized inner product and squared norm on a unit group. -/
def bracket (u v : (ZMod m)ˣ → ℂ) :=
  (∑ x, conj (u x) * v x) / (m.totient : ℂ)

def energy (u : (ZMod m)ˣ → ℂ) :=
  (∑ x, ‖u x‖^2) / (m.totient : ℝ)

def fourier (u : (ZMod m)ˣ → ℂ) (χ : DirichletCharacter ℂ m) :=
  bracket (fun x => χ x) u

def synth (S : Finset (DirichletCharacter ℂ m))
    (v : DirichletCharacter ℂ m → ℂ) (x : (ZMod m)ˣ) :=
  ∑ χ ∈ S, χ x * v χ

theorem energy_nonneg (u : (ZMod m)ˣ → ℂ) : 0 ≤ energy u := by
  unfold energy
  positivity

theorem bracket_self (u : (ZMod m)ˣ → ℂ) : bracket u u = (energy u : ℂ) := by
  simp only [bracket, energy, mul_comm (conj _), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]

theorem bracket_symm (u v : (ZMod m)ˣ → ℂ) : conj (bracket u v) = bracket v u := by
  simp only [bracket, map_div₀, map_natCast, map_sum, map_mul, starRingEnd_self_apply,
    mul_comm (conj _)]

theorem bracket_cauchy (u v : (ZMod m)ˣ → ℂ) :
    ‖bracket u v‖^2 ≤ energy u * energy v := by
  rw [bracket, energy, energy, norm_div, Complex.norm_natCast, div_pow, div_mul_div_comm,
    pow_two (m.totient : ℝ)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem synth_pair (S : Finset (DirichletCharacter ℂ m))
    (v : DirichletCharacter ℂ m → ℂ) (f : (ZMod m)ˣ → ℂ) :
    bracket (synth S v) f = ∑ χ ∈ S, conj (v χ) * fourier f χ := by
  simp only [synth, fourier, bracket, map_sum, map_mul, sum_mul, ← mul_div_assoc, mul_sum,
    ← sum_div]
  rw [sum_comm]
  simp only [mul_assoc, mul_left_comm]

theorem reconstruction (f : (ZMod m)ˣ → ℂ) : synth univ (fourier f) = f := by
  funext x
  have hp : (m.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  simp only [synth, fourier, bracket, ← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]
  have ha (y : (ZMod m)ˣ) : (∑ χ : DirichletCharacter ℂ m, χ x * (conj (χ y)*f y)) =
      if y = x then (m.totient : ℂ)*f y else 0 := by
    simp only [← mul_assoc, mul_comm _ (conj _)]
    rw [← sum_mul, character_orth (Units.isUnit y) x]
    simp only [Units.val_inj, ite_mul, zero_mul]
  simp_rw [ha]
  simp [hp]

theorem parseval (f : (ZMod m)ˣ → ℂ) :
    (∑ χ, ‖fourier f χ‖^2) = energy f := by
  have ht := synth_pair univ (fourier f) f
  rw [reconstruction, bracket_self] at ht
  simpa only [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_sum, Complex.ofReal_inj] using ht.symm

/-- The lifted function with the unit additive phase between consecutive
multiplicative convolutions. -/
def phasedLift (h : l ∣ m) (f : (ZMod l)ˣ → ℂ) :=
  mode h 1 f

theorem phasedLift_energy (h : l ∣ m) (f : (ZMod l)ˣ → ℂ) :
    energy (phasedLift h f) = energy f := by
  have hc : (Nat.card (unitsMap h).ker : ℝ) * l.totient = m.totient :=
    by exact_mod_cast ker_card h
  have hk : (Nat.card (unitsMap h).ker : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.card_pos (α := (unitsMap h).ker)).ne'
  have hl := lift_norm h 1 f
  simp only [one_mul] at hl
  simp only [energy, phasedLift, mode, norm_mul, char_norm, one_mul, hl, ← hc]
  exact mul_div_mul_left _ _ hk

omit [NeZero l] in
theorem matrix_as_coeff (h : l ∣ m) (χ ψ : DirichletCharacter ℂ m) :
    matrixEntry h χ ψ = fourier (fiberProj h 1 (fun x => χ x)) ψ := by
  simp only [matrixEntry, fourier, bracket, fiberProj, Nat.cast_one, one_mul,
    sub_eq_neg_add, map_add_eq_mul, ← mul_div_assoc, mul_sum, mul_assoc]

omit [NeZero l] in
theorem matrix_action (h : l ∣ m) (S : Finset (DirichletCharacter ℂ m))
    (v : DirichletCharacter ℂ m → ℂ) (ψ : DirichletCharacter ℂ m) :
    fourier (fiberProj h 1 (synth S v)) ψ = ∑ χ ∈ S, matrixEntry h χ ψ * v χ := by
  have hl (x : (ZMod m)ˣ) : fiberProj h 1 (synth S v) x =
      ∑ χ ∈ S, fiberProj h 1 (fun y => χ y) x * v χ := by
    simp only [fiberProj, synth, div_mul_eq_mul_div, ← sum_div, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  simp only [matrix_as_coeff, fourier, bracket, hl, div_mul_eq_mul_div, ← sum_div,
    mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

omit [NeZero l] in
theorem projection_energy (h : l ∣ m) (r : ℕ) (f : (ZMod m)ˣ → ℂ) :
    bracket f (fiberProj h r f) = (energy (fiberProj h r f) : ℂ) := by
  rw [← bracket_self, ← bracket_symm]
  have ha : bracket (fiberProj h r f) f = bracket (fiberProj h r f) (fiberProj h r f) := by
    obtain ⟨F,he⟩ := fiberProj_range h r f
    unfold bracket
    have hb := mode_pair h r F f
    rw [← he] at hb
    rw [hb]
  rw [ha, bracket_self, Complex.conj_ofReal]

omit [NeZero l] in
theorem synthesized_energy (h : l ∣ m) (S : Finset (DirichletCharacter ℂ m))
    (v : DirichletCharacter ℂ m → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hb : (∑ ψ ∈ S, ‖∑ χ ∈ S, matrixEntry h χ ψ * v χ‖^2) ≤ B^2 * ∑ χ ∈ S, ‖v χ‖^2) :
    energy (fiberProj h 1 (synth S v)) ≤ B * ∑ χ ∈ S, ‖v χ‖^2 := by
  let G := fiberProj h 1 (synth S v)
  have h1 : (energy G : ℂ) = ∑ ψ ∈ S, conj (v ψ) * fourier G ψ :=
    (projection_energy h 1 (synth S v)).symm.trans (synth_pair _ _ _)
  have h2 : energy G ≤ ∑ ψ ∈ S, ‖v ψ‖ * ‖fourier G ψ‖ := by
    have hv := norm_sum_le S (fun ψ => conj (v ψ) * fourier G ψ)
    simpa only [← h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (energy_nonneg G),
      norm_mul, Complex.norm_conj] using hv
  have h3 : (∑ ψ ∈ S, ‖fourier G ψ‖^2) ≤ B^2 * ∑ χ ∈ S, ‖v χ‖^2 := by
    simpa only [G, matrix_action] using hb
  refine le_of_sq_le_sq ?_ (by positivity)
  refine (pow_le_pow_left₀ (energy_nonneg G) h2 2).trans
    ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
  rw [mul_pow, pow_two (∑ χ ∈ S, ‖v χ‖^2), mul_left_comm (B^2)]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- From a bound for the compressed Gram matrix to the exceptional
coefficient energy of every actual phased lift. -/
theorem exceptional_lift (h : l ∣ m) (S : Finset (DirichletCharacter ℂ m))
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ v : DirichletCharacter ℂ m → ℂ,
      (∑ ψ ∈ S, ‖∑ χ ∈ S, matrixEntry h χ ψ * v χ‖^2) ≤ B^2 * ∑ χ ∈ S, ‖v χ‖^2)
    (f : (ZMod l)ˣ → ℂ) :
    (∑ χ ∈ S, ‖fourier (phasedLift h f) χ‖^2) ≤ B * energy f := by
  let u := phasedLift h f
  let v := fourier u
  let T := ∑ χ ∈ S, ‖v χ‖^2
  have ht : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have hv : bracket u (fiberProj h 1 (synth S v)) = (T:ℂ) := by
    have he : bracket u (fiberProj h 1 (synth S v)) = bracket u (synth S v) := by
      unfold bracket u phasedLift
      rw [mode_pair h 1 f (synth S v)]
    rw [he, ← bracket_symm, synth_pair]
    simp only [T, v, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_sum, Complex.conj_ofReal]
  have he := (bracket_cauchy u (fiberProj h 1 (synth S v))).trans
    (mul_le_mul_of_nonneg_left (synthesized_energy h S v B hB (hb v)) (energy_nonneg u))
  rw [hv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht,
    show energy u = energy f from phasedLift_energy h f] at he
  change T^2 ≤ energy f * (B*T) at he
  change T ≤ B * energy f
  rcases ht.eq_or_lt with h0|hp
  · rw [← h0]; exact mul_nonneg hB (energy_nonneg f)
  · rw [sq, ← mul_assoc, mul_comm (energy f)] at he
    exact le_of_mul_le_mul_right he hp

/-- Bound the energy of a single projected character by completing
the unit average to all additive frequencies modulo g. -/
theorem projected_character [NeZero g] (h : l ∣ m) (hm : m = g*l)
    (χ : DirichletCharacter ℂ m) :
    energy (fiberProj h 1 (fun x => χ x)) ≤
      (g:ℝ) / (g.totient : ℝ)^2 := by
  let D := (unitsMap h).ker
  let U : D → ZMod g := fun t => kernelIndex h t
  have hin : Function.Injective U := by
    intro a b he
    have ha := congrArg ZMod.val he
    simp only [U, ZMod.val_natCast, Nat.mod_eq_of_lt (kernel_param h hm _).1] at ha
    exact kernel_injection h hm ha
  let v : D → ℂ := fun t => χ t.val.val
  let K (x : ZMod g) := ∑ t, stdAddChar (U t*x) * v t
  have hgm : g ∣ m := hm ▸ Nat.dvd_mul_right _ _
  have hf (x : (ZMod m)ˣ) : fiberProj h 1 (fun y => χ y) x =
      K (unitsMap hgm x).val * χ x / (Nat.card D : ℂ) := by
    unfold fiberProj
    simp only [phase_reduce h hm]
    simp only [K, v, U, Nat.cast_one, mul_one, unitsMap_val,
      sum_mul, Units.val_mul, map_mul, mul_assoc]
    rfl
  have hu := uniform_units hgm (fun x => ((‖K x.val‖^2 : ℝ) : ℂ))
  have he : (∑ x : (ZMod m)ˣ, ‖K (unitsMap hgm x).val‖^2) / (m.totient : ℝ) =
      (∑ x : (ZMod g)ˣ, ‖K x.val‖^2) / (g.totient : ℝ) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast] using hu
  have hsum : (∑ x : (ZMod g)ˣ, ‖K x.val‖^2) ≤ (g:ℝ) * (Nat.card D : ℝ) := by
    refine le_trans (b := ∑ x : ZMod g, ‖K x‖^2) ?_ ?_
    · refine sum_le_sum_of_injOn Units.val Units.val_injective.injOn (subset_univ _) ?_ ?_
      · exact fun _ _ => le_rfl
      · exact fun _ _ _ => sq_nonneg _
    · unfold K
      rw [parseval_injection v U hin]
      simp only [v, χ.unit_norm_eq_one, one_pow, sum_const, card_univ, nsmul_eq_mul,
        mul_one, ← Nat.card_eq_fintype_card]
      exact le_rfl
  have hg : 0 < (g.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos g)
  have hd : (g.totient:ℝ) ≤ Nat.card D := by exact_mod_cast kernel_size h hm
  have hp := hg.trans_le hd
  simp only [energy, hf, norm_div, norm_mul, χ.unit_norm_eq_one, mul_one, Complex.norm_natCast,
    div_pow, ← sum_div]
  rw [div_right_comm, he]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsum hg.le)
    (sq_nonneg _)).trans ?_
  rw [show (g:ℝ) * Nat.card D / g.totient / (Nat.card D : ℝ)^2 =
       (g:ℝ) / ((g.totient : ℝ) * Nat.card D) by field_simp, sq]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left hd hg.le)

/-- All entries obey the same bound by positivity of the projection. -/
theorem matrix_sharp [NeZero g] (h : l ∣ m) (hm : m = g*l)
    (χ ψ : DirichletCharacter ℂ m) :
    ‖matrixEntry h χ ψ‖ ≤ (g:ℝ) / (g.totient : ℝ)^2 := by
  let P := fiberProj h 1
  let u := fun x : (ZMod m)ˣ => χ x
  let v := fun x : (ZMod m)ˣ => ψ x
  have ht : bracket v (P u) = bracket (P v) (P u) := by
    obtain ⟨F,hF⟩ := fiberProj_range h 1 u
    rw [← bracket_symm, ← bracket_symm (P u) (P v)]
    refine congrArg conj ?_
    change bracket (fiberProj h 1 u) v = bracket (fiberProj h 1 u) (fiberProj h 1 v)
    rw [hF, bracket, bracket, mode_pair]
  rw [matrix_as_coeff, fourier, ht]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq ((g:ℝ) / (g.totient : ℝ)^2)]
  exact (bracket_cauchy (P v) (P u)).trans (mul_le_mul
    (projected_character h hm ψ) (projected_character h hm χ)
    (energy_nonneg (P u)) (by positivity))


/-- Bound the actual matrix obtained by keeping a set of characters on
both sides of the conjugated lift projection. Only the cardinality
within each coset enters. -/
theorem compressed [NeZero g] (h : l ∣ m) (hm : m = g*l) (hg : 0 < g)
    (S : Finset (DirichletCharacter ℂ m)) (f : DirichletCharacter ℂ m → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ χ ∈ S, ∀ U : Finset (DirichletCharacter ℂ m), U ⊆ S →
      (∀ ψ ∈ U, (χ * ψ⁻¹).FactorsThrough g) → (U.card : ℝ) ≤ B) :
    (∑ ψ ∈ S, ‖∑ χ ∈ S, matrixEntry h χ ψ * f χ‖^2) ≤
      (B * ((g:ℝ) / (g.totient : ℝ)^2))^2 * ∑ χ ∈ S, ‖f χ‖^2 := by
  classical
  let W := (g:ℝ) / (g.totient : ℝ)^2
  have hw : 0 ≤ W := by unfold W; positivity
  have hsum (χ : DirichletCharacter ℂ m) (hχ : χ ∈ S)
      (K : DirichletCharacter ℂ m → ℂ) (hk : ∀ ψ, ‖K ψ‖ ≤ W)
      (hz : ∀ ψ, ¬(χ * ψ⁻¹).FactorsThrough g → K ψ = 0) :
      ∑ ψ ∈ S, ‖K ψ‖ ≤ B * W := by
    let U := S.filter (fun ψ => (χ * ψ⁻¹).FactorsThrough g)
    have hc := hb χ hχ U (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
    rw [← sum_subset (show U ⊆ S from filter_subset _ _) (fun ψ hψ ha =>
      by rw [hz ψ (fun h' => ha (mem_filter.mpr ⟨hψ,h'⟩)), norm_zero])]
    refine (sum_le_card_nsmul U _ W (fun ψ _ => hk ψ)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc hw
  rw [pow_two]
  refine schur S S (fun ψ χ => matrixEntry h χ ψ) f _ _ (mul_nonneg hB hw) ?_ ?_
  · intro ψ hψ
    refine hsum ψ hψ _ (fun χ => matrix_sharp h hm χ ψ) ?_
    intro χ hne
    refine matrix_vanish h hm hg χ ψ ?_
    rintro ⟨hgm, ρ, hρ⟩
    exact hne ⟨hgm, ρ⁻¹, by rw [map_inv, ← hρ, mul_inv_rev, inv_inv]⟩
  · intro χ hχ
    exact hsum χ hχ _ (matrix_sharp h hm χ) (matrix_vanish h hm hg χ)

/-- Main finite estimate in the large first-gcd case of Lemma 3.1.
All coset cardinalities are derived from the digit data. T is an upper
bound for the number of representations of a product. -/
theorem spectral_bound {m g l : ℕ} [NeZero m] [NeZero g] [NeZero l]
    (h : l ∣ m) (hm : m = g*l)
    {X : Type*} [Fintype X] (v : X → ℕ) (c : X → ℂ) (r : ℕ)
    {Z T : ℕ} {W t : ℝ} (ht : 0 < t) (hz : ∀ x, v x ≤ Z)
    (hv : ∀ x, (v x).Coprime m) (hc : ∀ x, ‖c x‖ ≤ W)
    (hf : ∀ w, #{x : Fin r → X | (∏ i, v (x i)) = w} ≤ T)
    (S : Finset (DirichletCharacter ℂ m))
    (he : ∀ χ ∈ S, t ≤ ‖spectrum v c χ‖)
    (f : DirichletCharacter ℂ m → ℂ) :
    (∑ ψ ∈ S, ‖∑ χ ∈ S, matrixEntry h χ ψ * f χ‖^2) ≤
      ((Fintype.card X : ℝ)^r * (((Z^r/g+1)*T : ℕ) * ((g : ℝ) * (W^r)^2)) / t^(2*r) *
       ((g:ℝ) / (g.totient : ℝ)^2))^2 *
        ∑ χ ∈ S, ‖f χ‖^2 := by
  have hgm : g ∣ m := hm ▸ Nat.dvd_mul_right _ _
  refine compressed h hm (NeZero.pos _) S f _ ?_ ?_
  · have hW : 0 ≤ (W^r)^2 := sq_nonneg _
    positivity
  · intro ψ _ U hU hu
    exact exceptional v c r ht hz hv hc hf hgm ψ U (fun χ hχ => he χ (hU hχ)) hu

/-- Finite statement with the factorization count deduced from digit
eligibility alone. Here W already includes the rescaled bin weight. -/
theorem eligible_spectrum {m g l : ℕ} [NeZero m] [NeZero g] [NeZero l]
    (h : l ∣ m) (hm : m = g*l)
    {X : Type*} [Fintype X] (v : X → ℕ) (c : X → ℂ) (r : ℕ)
    {Z K P A : ℕ} {W t : ℝ} (ht : 0 < t) (hz : ∀ x, v x ≤ Z)
    (hv : ∀ x, (v x).Coprime m) (hc : ∀ x, ‖c x‖ ≤ W)
    (hin : Function.Injective v) (hpos : ∀ x, 0 < v x) (hr : 0 < r)
    (hk : Z ≤ 2^K) (ha : ∀ x, ∑ p ∈ Ioc P Z, (v x).factorization p ≤ A)
    (S : Finset (DirichletCharacter ℂ m))
    (he : ∀ χ ∈ S, t ≤ ‖spectrum v c χ‖)
    (f : DirichletCharacter ℂ m → ℂ) :
    (∑ ψ ∈ S, ‖∑ χ ∈ S, matrixEntry h χ ψ * f χ‖^2) ≤
      ((Fintype.card X : ℝ)^r *
       (((Z^r/g+1)*((K+1)^(r*P)*r^(r*A)) : ℕ) * ((g : ℝ) * (W^r)^2)) / t^(2*r) *
       ((g:ℝ) / (g.totient : ℝ)^2))^2 *
        ∑ χ ∈ S, ‖f χ‖^2 :=
  spectral_bound h hm v c r ht hz hv hc
    (multiplicity v hin hpos r Z K P A hr hz hk ha) S he f

/-- Large first gcd, with per-coset multiplicity supplied by the digit
count and the product factorization bound. -/
theorem eligible_lift [NeZero g] (h : l ∣ m) (hm : m = g*l)
    {X : Type*} [Fintype X] (v : X → ℕ) (c : X → ℂ) (r : ℕ)
    {Z K P A : ℕ} {W t : ℝ} (ht : 0 < t) (hz : ∀ x, v x ≤ Z)
    (hv : ∀ x, (v x).Coprime m) (hc : ∀ x, ‖c x‖ ≤ W)
    (hin : Function.Injective v) (hpos : ∀ x, 0 < v x) (hr : 0 < r)
    (hk : Z ≤ 2^K) (ha : ∀ x, ∑ p ∈ Ioc P Z, (v x).factorization p ≤ A)
    (S : Finset (DirichletCharacter ℂ m))
    (he : ∀ χ ∈ S, t ≤ ‖spectrum v c χ‖)
    (f : (ZMod l)ˣ → ℂ) :
    (∑ χ ∈ S, ‖fourier (phasedLift h f) χ‖^2) ≤
      ((Fintype.card X : ℝ)^r *
       (((Z^r/g+1)*((K+1)^(r*P)*r^(r*A)) : ℕ) * ((g : ℝ) * (W^r)^2)) / t^(2*r) *
       ((g:ℝ) / (g.totient : ℝ)^2)) * energy f := by
  refine exceptional_lift h S _ ?_
    (eligible_spectrum h hm v c r ht hz hv hc hin hpos hr hk ha S he) f
  have hw : 0 ≤ (W^r)^2 := sq_nonneg _
  positivity

omit [NeZero l] in
/-- A phased lift of a character has a Gauss sum as coefficient.
This bound is uniform in the two characters, also for imprimitive ones. -/
theorem character_lift (h : l ∣ m) (χ : DirichletCharacter ℂ l)
    (ψ : DirichletCharacter ℂ m) :
    ‖fourier (phasedLift h (fun x => χ x)) ψ‖ ≤ √(m:ℝ) / m.totient := by
  have ht (x : (ZMod m)ˣ) : DirichletCharacter.changeLevel h χ x = χ (unitsMap h x) :=
    congrArg Units.val (DFunLike.congr_fun (DirichletCharacter.changeLevel_toUnitHom χ h) x)
  refine le_trans (le_of_eq (congrArg norm ?_))
    (kernel_bound (dvd_refl m) (DirichletCharacter.changeLevel h χ * ψ⁻¹) (-1))
  unfold fourier bracket phasedLift mode
  refine congrArg (· / (m.totient : ℂ)) (sum_congr rfl fun x _ => ?_)
  rw [MulChar.mul_apply, ht, ← MulChar.star_apply', Complex.star_def, unitsMap_self]
  simp only [MonoidHom.id_apply, Units.val_neg, Units.val_one, mul_neg, mul_one, Nat.cast_one,
    one_mul]
  ring

omit [NeZero l] in
theorem lift_synth (h : l ∣ m) (S : Finset (DirichletCharacter ℂ l))
    (v : DirichletCharacter ℂ l → ℂ) (ψ : DirichletCharacter ℂ m) :
    fourier (phasedLift h (synth S v)) ψ =
      ∑ χ ∈ S, fourier (phasedLift h (fun x => χ x)) ψ * v χ := by
  simp only [fourier, bracket, phasedLift, mode, synth, div_mul_eq_mul_div,
    ← sum_div, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

omit [NeZero l] in
/-- Small first gcd, with two arbitrary exceptional sets. -/
theorem two_sets (h : l ∣ m) (S : Finset (DirichletCharacter ℂ l))
    (T : Finset (DirichletCharacter ℂ m)) (v : DirichletCharacter ℂ l → ℂ) :
    (∑ ψ ∈ T, ‖fourier (phasedLift h (synth S v)) ψ‖^2) ≤
      (S.card * (√(m:ℝ) / m.totient)) * (T.card * (√(m:ℝ) / m.totient)) *
        ∑ χ ∈ S, ‖v χ‖^2 := by
  simp_rw [lift_synth]
  refine schur T S (fun ψ χ => fourier (phasedLift h (fun x => χ x)) ψ) v _ _
    (by positivity) ?_ ?_
  · intro ψ _
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun χ _ => character_lift h χ ψ
  · intro χ _
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun ψ _ => character_lift h χ ψ

/-- The first convolution, including the minus sign and arbitrary
complex weights. The alphabet v corresponds to the reduced digit. -/
def conv {X : Type*} [Fintype X] (v : X → ℕ) (c : X → ℂ)
    (hv : ∀ i, (v i).Coprime m) (f : (ZMod m)ˣ → ℂ) (x : (ZMod m)ˣ) :=
  ∑ i, c i * f ((-unitOfCoprime (v i) (hv i))*x)

theorem fourier_shift (u : (ZMod m)ˣ) (f : (ZMod m)ˣ → ℂ)
    (χ : DirichletCharacter ℂ m) :
    fourier (fun x => f (u*x)) χ = χ u * fourier f χ := by
  simp only [fourier, bracket, ← mul_div_assoc, mul_sum]
  refine congrArg (· / (m.totient : ℂ)) (Fintype.sum_equiv (Equiv.mulLeft u) _ _ ?_)
  intro x
  have he : χ u * conj (χ u) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, χ.unit_norm_eq_one u]
    simp
  rw [Equiv.coe_mulLeft, Units.val_mul, map_mul χ, map_mul (conj : ℂ →+* ℂ),
    ← mul_assoc, ← mul_assoc, he, one_mul]

variable {X : Type*} [Fintype X]
theorem conv_coeff (v : X → ℕ) (c : X → ℂ) (hv : ∀ i, (v i).Coprime m)
    (f : (ZMod m)ˣ → ℂ) (χ : DirichletCharacter ℂ m) :
    fourier (conv v c hv f) χ = χ (-1) * spectrum v c χ * fourier f χ := by
  calc
    _ = ∑ i, c i * fourier (fun x => f ((-unitOfCoprime (v i) (hv i))*x)) χ := by
      simp only [conv, fourier, bracket, ← mul_div_assoc, mul_sum, ← sum_div]
      rw [sum_comm]
      exact congrArg (· / (m.totient : ℂ))
        (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _)
    _ = _ := by
      rw [spectrum, mul_sum, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [fourier_shift, Units.val_neg, ← neg_one_mul (↑(unitOfCoprime (v i) (hv i)) : ZMod m),
        map_mul χ]
      change c i * (χ (-1) * χ (v i) * fourier f χ) = _
      ring

theorem conv_norm (v : X → ℕ) (c : X → ℂ) (hv : ∀ i, (v i).Coprime m)
    (f : (ZMod m)ˣ → ℂ) (χ : DirichletCharacter ℂ m) :
    ‖fourier (conv v c hv f) χ‖ = ‖spectrum v c χ‖ * ‖fourier f χ‖ := by
  have he : ‖χ (-1)‖ = 1 := χ.unit_norm_eq_one (-1)
  rw [conv_coeff, norm_mul, norm_mul, he, one_mul]

theorem conv_energy (v : X → ℕ) (c : X → ℂ) (hv : ∀ i, (v i).Coprime m)
    (f : (ZMod m)ˣ → ℂ) (B : ℝ) (hb : ∀ χ : DirichletCharacter ℂ m, ‖spectrum v c χ‖ ≤ B) :
    energy (conv v c hv f) ≤ B^2 * energy f := by
  rw [← parseval, ← parseval f, mul_sum]
  refine sum_le_sum fun χ _ => ?_
  rw [conv_norm, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb χ) 2) (sq_nonneg _)

/-- Split the last convolution at an arbitrary positive threshold. -/
theorem conv_split (v : X → ℕ) (c : X → ℂ) (hv : ∀ i, (v i).Coprime m)
    (f : (ZMod m)ˣ → ℂ) (B t : ℝ) (hb : ∀ χ : DirichletCharacter ℂ m, ‖spectrum v c χ‖ ≤ B)
    (S : Finset (DirichletCharacter ℂ m)) (hs : ∀ χ ∉ S, ‖spectrum v c χ‖ ≤ t) :
    energy (conv v c hv f) ≤
      t^2 * energy f + B^2 * ∑ χ ∈ S, ‖fourier f χ‖^2 := by
  classical
  rw [← parseval, ← parseval f, ← sum_sdiff (subset_univ S)]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ (univ \ S)) (fun _ _ _ => by positivity))
      (sq_nonneg t))
    rw [mul_sum]
    refine sum_le_sum fun χ h => ?_
    rw [conv_norm, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hs χ (mem_sdiff.mp h).2) _) (sq_nonneg _)
  · rw [mul_sum]
    refine sum_le_sum fun χ _ => ?_
    rw [conv_norm, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb χ) _) (sq_nonneg _)

open scoped Classical

/-- Orthogonality in the multiplicative character index. -/
theorem coeff_char (χ ψ : DirichletCharacter ℂ m) :
    fourier (fun x => χ x) ψ = if χ = ψ then 1 else 0 := by
  have he (x : (ZMod m)ˣ) : conj (ψ x) * χ x = (χ*ψ⁻¹) x := by
    rw [MulChar.mul_apply, ← MulChar.star_apply', Complex.star_def, mul_comm]
  simp only [fourier, bracket, he]
  by_cases h : χ = ψ
  · have ht : (m.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne'
    simp only [h, mul_inv_cancel, MulChar.one_apply_coe, sum_const, card_univ,
      ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one, div_self ht, ite_true]
  · have h0 : χ*ψ⁻¹ ≠ 1 := fun he => h (mul_inv_eq_one.mp he)
    have hs : (∑ x : (ZMod m)ˣ, (χ*ψ⁻¹) x) = ∑ y : ZMod m, (χ*ψ⁻¹) y := by
      refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ (fun _ => rfl)
      intro y hy
      exact (χ*ψ⁻¹).map_nonunit (show ¬IsUnit y from hy)
    rw [hs, MulChar.sum_eq_zero_of_ne_one h0, zero_div, ite_eq_right h]

theorem coeff_synth (S : Finset (DirichletCharacter ℂ m))
    (v : DirichletCharacter ℂ m → ℂ) (ψ : DirichletCharacter ℂ m) :
    fourier (synth S v) ψ = if ψ ∈ S then v ψ else 0 := by
  calc
    _ = ∑ χ ∈ S, fourier (fun x => χ x) ψ * v χ := by
      simp only [fourier, bracket, synth, div_mul_eq_mul_div, ← sum_div, mul_sum, sum_mul,
        mul_assoc]
      rw [sum_comm]
    _ = _ := by simp only [coeff_char, ite_mul, one_mul, zero_mul, sum_ite_eq']

theorem energy_synth (S : Finset (DirichletCharacter ℂ m))
    (v : DirichletCharacter ℂ m → ℂ) :
    energy (synth S v) = ∑ χ ∈ S, ‖v χ‖^2 := by
  rw [← parseval]
  simp only [coeff_synth, apply_ite norm, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0),
    ← sum_filter, filter_mem_eq_inter, univ_inter]

theorem lift_split (h : l ∣ m) (S : Finset (DirichletCharacter ℂ l))
    (T : Finset (DirichletCharacter ℂ m)) (f : (ZMod l)ˣ → ℂ) :
    (∑ ψ ∈ T, ‖fourier (phasedLift h f) ψ‖^2) ≤
      2 * (S.card * (√(m:ℝ) / m.totient) * (T.card * (√(m:ℝ) / m.totient)) * energy f) +
      2 * ∑ χ ∈ Sᶜ, ‖fourier f χ‖^2 := by
  let v := fourier f
  have he (ψ : DirichletCharacter ℂ m) :
      fourier (phasedLift h f) ψ = fourier (phasedLift h (synth S v)) ψ +
        fourier (phasedLift h (synth Sᶜ v)) ψ := by
    have ha := lift_synth h univ v ψ
    rw [show synth univ v = f from reconstruction f, ← sum_add_sum_compl S,
        ← lift_synth, ← lift_synth] at ha
    exact ha
  have hb (x y : ℂ) : ‖x+y‖^2 ≤ 2*‖x‖^2 + 2*‖y‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans (by nlinarith [sq_nonneg (‖x‖-‖y‖)])
  simp_rw [he]
  refine (sum_le_sum fun ψ _ => hb _ _).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left ((two_sets h S T v).trans ?_) (by norm_num))
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← parseval]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => sq_nonneg _
  · refine (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => sq_nonneg _)).trans ?_
    rw [parseval, phasedLift_energy, energy_synth]

/-- One finite set of reduced digits v with its complex convolution
weights. The constants remain explicit throughout. -/
structure Alphabet (m : ℕ) (X : Type*) [Fintype X] where
  v : X → ℕ
  c : X → ℂ
  hv : ∀ x, (v x).Coprime m
  hin : Function.Injective v
  hpos : ∀ x, 0 < v x
  Z : ℕ
  K : ℕ
  P : ℕ
  A : ℕ
  W : ℝ
  hz : ∀ x, v x ≤ Z
  hc : ∀ x, ‖c x‖ ≤ W
  hk : Z ≤ 2^K
  ha : ∀ x, ∑ p ∈ Ioc P Z, (v x).factorization p ≤ A

namespace Alphabet
variable {Y : Type*} [Fintype Y] (d : Alphabet m Y)

def mass := ∑ i, ‖d.c i‖

def large (t : ℝ) :=
  univ.filter (fun χ : DirichletCharacter ℂ m => t ≤ ‖spectrum d.v d.c χ‖)

def bound (g r : ℕ) (t : ℝ) :=
  (Fintype.card Y : ℝ)^r *
   (((d.Z^r/g+1)*((d.K+1)^(r*d.P)*r^(r*d.A)) : ℕ) *
      ((g : ℝ) * (d.W^r)^2)) / t^(2*r)

def applyConv := conv d.v d.c d.hv

omit [NeZero m] in
theorem spectral_mass (χ : DirichletCharacter ℂ m) : ‖spectrum d.v d.c χ‖ ≤ d.mass := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)

theorem mass_bound (f : (ZMod m)ˣ → ℂ) : energy (d.applyConv f) ≤ d.mass^2 * energy f :=
  conv_energy d.v d.c d.hv f d.mass d.spectral_mass

theorem last_step (f : (ZMod m)ˣ → ℂ) (t : ℝ) :
    energy (d.applyConv f) ≤ t^2 * energy f +
      d.mass^2 * ∑ χ ∈ d.large t, ‖fourier f χ‖^2 := by
  refine conv_split d.v d.c d.hv f d.mass t d.spectral_mass (d.large t) ?_
  intro χ h
  exact le_of_not_ge (fun ht => h (mem_filter.mpr ⟨mem_univ _,ht⟩))

theorem small_sum (f : (ZMod m)ˣ → ℂ) (t : ℝ) :
    (∑ χ ∈ (d.large t)ᶜ, ‖fourier (d.applyConv f) χ‖^2) ≤ t^2 * energy f := by
  rw [← parseval]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ (d.large t)ᶜ) (fun _ _ _ => by positivity))
    (sq_nonneg t))
  rw [mul_sum]
  refine sum_le_sum fun χ h => ?_
  rw [applyConv, conv_norm, mul_pow]
  have hh : ‖spectrum d.v d.c χ‖ ≤ t :=
    le_of_not_ge fun ht => (mem_compl.mp h) (mem_filter.mpr ⟨mem_univ _,ht⟩)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hh _) (sq_nonneg _)

theorem count (r : ℕ) (hr : 0 < r) (t : ℝ) (ht : 0 < t) :
    ((d.large t).card : ℝ) ≤ d.bound m r t := by
  refine exceptional d.v d.c r ht d.hz d.hv d.hc
    (multiplicity d.v d.hin d.hpos r d.Z d.K d.P d.A hr d.hz d.hk d.ha)
    (dvd_refl m) 1 (d.large t) (fun χ h => (mem_filter.mp h).2) ?_
  intro χ _
  exact ⟨dvd_refl m,_,(DirichletCharacter.changeLevel_self _).symm⟩

end Alphabet

section TwoBlocks
variable {X Y : Type*} [Fintype X] [Fintype Y] (h : l ∣ m)
    (d : Alphabet l X) (e : Alphabet m Y)

/-- Two consecutive rescaled convolutions, with the intervening phase
and the lift. A final phased lift leaves normalized energy unchanged. -/
def twoBlocks (f : (ZMod l)ˣ → ℂ) := e.applyConv (phasedLift h (d.applyConv f))

/-- Large first gcd case. Only the second bin needs a moment estimate. -/
theorem large_gcd [NeZero g] (hm : m = g*l) (r : ℕ) (hr : 0 < r)
    (t : ℝ) (ht : 0 < t) (f : (ZMod l)ˣ → ℂ) :
    energy (twoBlocks h d e f) ≤
      (t^2 + e.mass^2 * (e.bound g r t *
        ((g:ℝ) / (g.totient : ℝ)^2))) * (d.mass^2 * energy f) := by
  have he := eligible_lift h hm e.v e.c r ht e.hz e.hv e.hc e.hin e.hpos hr e.hk e.ha
    (e.large t) (fun χ hχ => (mem_filter.mp hχ).2) (d.applyConv f)
  have hn : 0 ≤ e.bound g r t := by
    unfold Alphabet.bound
    positivity
  refine (e.last_step _ t).trans ?_
  rw [phasedLift_energy, add_mul, mul_assoc (e.mass^2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (d.mass_bound f) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left (d.mass_bound f)
      (mul_nonneg hn (by positivity)))) (sq_nonneg _))

/-- Small first gcd case. The moments for the two alphabets may use
different orders. The factor two comes from splitting the first spectrum. -/
theorem small_gcd (p r : ℕ) (hp : 0 < p) (hr : 0 < r)
    (t : ℝ) (ht : 0 < t) (f : (ZMod l)ˣ → ℂ) :
    energy (twoBlocks h d e f) ≤ t^2 * (d.mass^2 * energy f) +
      e.mass^2 * (2 * ((d.bound l p t * (√(m:ℝ) / m.totient)) *
        (e.bound m r t * (√(m:ℝ) / m.totient)) * (d.mass^2 * energy f)) +
        2 * (t^2 * energy f)) := by
  refine (e.last_step _ t).trans ?_
  rw [phasedLift_energy]
  refine add_le_add (mul_le_mul_of_nonneg_left (d.mass_bound f) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left ((lift_split h (d.large t) (e.large t) (d.applyConv f)).trans ?_)
      (sq_nonneg _))
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_le_mul_of_nonneg_left (d.small_sum f t) (by norm_num))
  have hh := d.count p hp t ht
  have hi := e.count r hr t ht
  have hn := (Nat.cast_nonneg _).trans hh
  have hn' := (Nat.cast_nonneg _).trans hi
  refine mul_le_mul ?_ (d.mass_bound f) (energy_nonneg _) (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hh (by positivity))
    (mul_le_mul_of_nonneg_right hi (by positivity)) (by positivity) (by positivity)
end TwoBlocks

section CountingMeasure
variable {d : ℕ} [NeZero d] [NeZero g]

/-- Restore the scalar and use counting measure on the two unit groups.
A factor 1/g in the coefficients costs only 1/g in the squared norm. -/
theorem unscale (h : l ∣ m) (hm : m = g*l) (u : (ZMod l)ˣ → ℂ)
    (v : (ZMod m)ˣ → ℂ) (C : ℝ) (hc : 0 ≤ C) (he : energy v ≤ C * energy u) :
    (∑ x, ‖v x / (g:ℂ)‖^2) ≤ C / g * ∑ y, ‖u y‖^2 := by
  have hg : (0:ℝ) < g := by exact_mod_cast NeZero.pos g
  have hl : (0:ℝ) < l.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos l)
  have hr : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  have hk : (m.totient:ℝ) ≤ (g:ℝ) * l.totient := by
    exact_mod_cast (ker_card h).symm.le.trans (Nat.mul_le_mul_right _ (lift_bound h hm))
  unfold energy at he
  rw [div_le_iff₀ hr] at he
  simp only [norm_div, div_pow, Complex.norm_natCast, ← sum_div]
  rw [div_le_iff₀ (sq_pos_of_pos hg)]
  refine he.trans ((mul_le_mul_of_nonneg_left hk
    (mul_nonneg hc (by positivity))).trans (le_of_eq ?_))
  field_simp

/-- Counting measure bound between the first input and the final output
of two consecutive blocks, including both additive phases. -/
theorem blocks_counting {j : ℕ} [NeZero j] {X Y : Type*} [Fintype X] [Fintype Y]
    (h : l ∣ m) (h' : m ∣ d) (hm : m = g*l) (hd : d = j*m)
    (p : Alphabet l X) (q : Alphabet m Y) (f : (ZMod l)ˣ → ℂ)
    (C : ℝ) (hc : 0 ≤ C) (he : energy (twoBlocks h p q f) ≤ C * energy f) :
    (∑ x, ‖phasedLift h' (twoBlocks h p q f) x / ((j:ℂ)*g)‖^2) ≤
      C / ((j:ℝ)*g) * ∑ y, ‖f y‖^2 := by
  have hh : d = j*g*l := by rw [hd, hm, mul_assoc]
  have ht := unscale (h.trans h') hh f (phasedLift h' (twoBlocks h p q f)) C hc
    ((phasedLift_energy h' _).le.trans he)
  simpa only [Nat.cast_mul] using ht

end CountingMeasure

end
end PierceResidues.Fourier
