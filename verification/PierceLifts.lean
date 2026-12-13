module

public import PierceLow
public import Mathlib.Data.ZMod.Basic

/-!
The additive phases on the lifts in Section 3.3. Given m = K D
and a unit x modulo m, the remaining points over x mod K are
x + K t with 0 ≤ t < D and gcd(x + K t, D) = 1. All calculations
use natural representatives and primitive complex roots of unity.
-/

@[expose] public section

namespace PierceResidues.Lifts

open Finset
open Nat (Coprime)
open scoped ComplexConjugate ArithmeticFunction.Moebius

noncomputable section

variable {d a b K x c r s : ℕ} {z : ℂ}

/-- Reduce the exponent at a primitive root. -/
theorem root_mod (hz : IsPrimitiveRoot z d) (a : ℕ) : z^(a%d) = z^a := by
  calc
    z^(a%d) = z^(a%d + d * (a/d)) := by rw [pow_add, pow_mul, hz.pow_eq_one]; simp
    _ = z^a := by rw [Nat.mod_add_div]

theorem root_congr (hz : IsPrimitiveRoot z d) (he : a ≡ b [MOD d]) :
    z^a = z^b := by
  rw [← root_mod hz a, ← root_mod hz b, show a%d = b%d from he]

theorem root_norm (hd : 0 < d) (hz : IsPrimitiveRoot z d) (a : ℕ) : ‖z^a‖ = 1 := by
  rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hd.ne', one_pow]

theorem mul_star (a : ℂ) : a * conj a = (↑(‖a‖^2) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Orthogonality on the full additive group, used on every fiber. -/
theorem roots (hd : 0 < d) (hz : IsPrimitiveRoot z d) (ha : a < d) (hb : b < d) :
    (∑ j ∈ range d, z^(j*a) * conj (z^(j*b))) =
       if a = b then (d : ℂ) else 0 := by
  by_cases he : a = b
  · subst b
    simp only [mul_star, root_norm hd hz]
    simp
  rw [ite_eq_right he]
  let w := z^a * conj (z^b)
  have hw : w ≠ 1 := by
    intro h
    have h₁ : z^b * conj (z^b) = 1 := by rw [mul_star, root_norm hd hz]; simp
    have h₂ : z^a = z^b := by
      have : conj (z ^ b) ≠ 0 := right_ne_zero_of_mul (by rw [h₁]; exact one_ne_zero : z^b * conj (z^b) ≠ 0)
      exact mul_right_cancel₀ this (h.trans h₁.symm)
    exact he (hz.pow_inj ha hb h₂)
  have hpow : w^d = 1 := by
    rw [show w = z^a * conj (z^b) from rfl, mul_pow, ← map_pow,
      ← pow_mul, ← pow_mul, mul_comm a, mul_comm b, pow_mul, pow_mul, hz.pow_eq_one]
    simp
  have h₃ : ∑ j ∈ range d, w^j = 0 := by
    have := geom_sum_mul w d
    rw [hpow, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hw)
  rw [← h₃]
  apply sum_congr rfl
  intro j _
  dsimp [w]
  rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm j, mul_comm j]


/-- Additive transform of a function on any subset of a fiber. -/
def coeff (z : ℂ) (F : ℕ → ℂ) (T : Finset ℕ) (r : ℕ) : ℂ :=
  ∑ t ∈ T, z^(r*t) * F t

theorem frame_sum (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (F : ℕ → ℂ) (T : Finset ℕ) (hT : T ⊆ range d) :
    ∑ r ∈ range d, ‖coeff z F T r‖^2 = d * ∑ t ∈ T, ‖F t‖^2 := by
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, ← mul_star]
  unfold coeff
  simp only [map_sum, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl (fun t ht => ?_)
  rw [sum_comm]
  have entry (u : ℕ) (hu : u ∈ T) :
      ∑ j ∈ range d, z^(j*t) * F t * conj (z^(j*u) * F u) =
        (if t = u then (d : ℂ) else 0) * (F t * conj (F u)) := by
    rw [← roots hd hz (mem_range.mp (hT ht)) (mem_range.mp (hT hu)), sum_mul]
    apply sum_congr rfl
    intro j _
    rw [map_mul, mul_mul_mul_comm]
  rw [sum_congr rfl entry]
  simp [ite_mul, ht]

/-- Squared norm of the Fourier projection onto one phase on a fiber. -/
def projectionSq (z : ℂ) (F : ℕ → ℂ) (T : Finset ℕ) (r : ℕ) : ℝ :=
  ∑ t ∈ T, ‖conj (z^(r*t)) * (coeff z F T r / (#T : ℂ))‖^2

theorem frame (hd : 0 < d) (hz : IsPrimitiveRoot z d) (F : ℕ → ℂ)
    (T : Finset ℕ) (hT : T ⊆ range d) (ht : 0 < #T) :
    ∑ r ∈ range d, projectionSq z F T r = (d : ℝ) / #T * ∑ t ∈ T, ‖F t‖^2 := by
  have aux (r : ℕ) : projectionSq z F T r = ‖coeff z F T r‖^2 / #T := by
    unfold projectionSq
    simp only [norm_mul, Complex.norm_conj, root_norm hd hz, one_mul, norm_div,
      Complex.norm_natCast, sum_const, nsmul_eq_mul]
    field_simp
  simp_rw [aux]
  simp only [div_eq_mul_inv, ← sum_mul, frame_sum hd hz F T hT]
  ring

/-- The lift can be tested at d rather than K*d when the base is a unit. -/
def fiber (K x d : ℕ) : Finset ℕ :=
  (range d).filter fun t => Coprime (x + K*t) d

theorem fiber_sub (K x d : ℕ) : fiber K x d ⊆ range d := filter_subset _ _

theorem fiber_test (hx : Coprime x K) (t d : ℕ) :
    t ∈ fiber K x d ↔ t < d ∧ Coprime (x + K*t) (K*d) := by
  rw [fiber, mem_filter, mem_range, Nat.coprime_mul_iff_right,
    Nat.coprime_add_mul_left_left, and_iff_right hx]


theorem fiber_frame (hd : 0 < d) (hz : IsPrimitiveRoot z d) (F : ℕ → ℂ)
    (K : ℕ) (hx : Coprime x d) :
    ∑ r ∈ range d, projectionSq z F (fiber K x d) r =
        (d : ℝ)/#(fiber K x d) * ∑ t ∈ fiber K x d, ‖F t‖^2 := by
  have h₀ : 0 ∈ fiber K x d := by
    rw [fiber, mem_filter, mem_range, mul_zero, add_zero]
    exact ⟨hd, hx⟩
  exact frame hd hz F _ (fiber_sub _ _ _) (card_pos.mpr ⟨0,h₀⟩)

/-- Change of variable in the lift coordinate at a unit. -/
theorem fiber_perm {g : ℕ} (hd : 0 < d) (hc : Coprime c d) (hg : Coprime g d)
    (K x : ℕ) (F : ℕ → ℂ) :
    ∑ t ∈ fiber (K*g) x d, F (c*g*t%d) = ∑ u ∈ fiber K (c*x) d, F u := by
  have change (t : ℕ) :
      Coprime (c*x + K*(c*g*t%d)) d ↔ Coprime (x+K*g*t) d := by
    have h : c*x+K*(c*g*t%d) ≡ c*(x+K*g*t) [MOD d] := by
      rw [show c*(x+K*g*t) = c*x + K*(c*g*t) by ring]
      exact ((Nat.mod_modEq (c*g*t) d).mul_left K).add_left _
    rw [Nat.coprime_iff_gcd_eq_one, h.gcd_eq, ← Nat.coprime_iff_gcd_eq_one,
      Nat.coprime_mul_iff_left, and_iff_right hc]
  let i := fun t => c*g*t%d
  have bij : Set.BijOn i (range d) (range d) := by
    have maps : Set.MapsTo i (range d) (range d) :=
      fun _ _ => mem_range.mpr (Nat.mod_lt _ hd)
    have inj : Set.InjOn i (range d) := by
      intro a ha b hb e
      exact (Nat.ModEq.cancel_left_of_coprime (hc.mul_left hg).symm e).eq_of_lt_of_lt
        (mem_range.mp ha) (mem_range.mp hb)
    exact ⟨maps, inj, surjOn_of_injOn_of_card_le i maps inj le_rfl⟩
  refine sum_bij (fun a _ => i a) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    obtain ⟨ha, hb⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨bij.1 ha, (change a).mpr hb⟩
  · intro a ha b hb
    exact bij.2.1 (mem_filter.mp ha).1 (mem_filter.mp hb).1
  · intro b hb
    obtain ⟨hb, ht⟩ := mem_filter.mp hb
    obtain ⟨a, ha, rfl⟩ := bij.2.2 hb
    exact ⟨a, mem_filter.mpr ⟨ha, (change a).mp ht⟩, rfl⟩


/-- Chinese remainder coordinates adapted to the two parts of D. -/
def pack (a b : ℕ) (v : ℕ × ℕ) := (b*v.1 + a*v.2)%(a*b)

theorem pack_left (a b : ℕ) (v : ℕ × ℕ) :
    pack a b v ≡ b*v.1 [MOD a] := by
  refine ((Nat.mod_modEq _ _).of_mul_right _).trans ?_
  simp

theorem pack_right (a b : ℕ) (v : ℕ × ℕ) :
    pack a b v ≡ a*v.2 [MOD b] := by
  refine ((Nat.mod_modEq _ _).of_mul_left _).trans ?_
  simp

theorem pack_bij (ha : 0 < a) (hb : 0 < b) (hab : Coprime a b) :
    Set.BijOn (pack a b) (range a ×ˢ range b : Finset _) (range (a*b)) := by
  have hm : Set.MapsTo (pack a b) (range a ×ˢ range b : Finset _) (range (a*b)) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  have hi : Set.InjOn (pack a b) (range a ×ˢ range b : Finset _) := by
    intro u hu v hv he
    simp only [mem_coe, mem_product, mem_range] at hu hv
    have hl := (pack_left a b u).symm
    have hr := (pack_right a b u).symm
    rw [he] at hl hr
    exact Prod.ext
      ((Nat.ModEq.cancel_left_of_coprime hab (hl.trans (pack_left a b v))).eq_of_lt_of_lt
        hu.1 hv.1)
      ((Nat.ModEq.cancel_left_of_coprime hab.symm (hr.trans (pack_right a b v))).eq_of_lt_of_lt
        hu.2 hv.2)
  exact ⟨hm, hi, surjOn_of_injOn_of_card_le _ hm hi (by simp)⟩

theorem pack_test (a b K x : ℕ) (u : ℕ × ℕ) :
    Coprime (x + K * pack a b u) (a*b) ↔
      Coprime (x + K*b*u.1) a ∧ Coprime (x + K*a*u.2) b := by
  rw [Nat.coprime_mul_iff_right]
  have hl := ((pack_left a b u).mul_left K).add_left x
  have hr := ((pack_right a b u).mul_left K).add_left x
  rw [← mul_assoc] at hl hr
  simp only [Nat.coprime_iff_gcd_eq_one, hl.gcd_eq, hr.gcd_eq]

theorem fiber_product (ha : 0 < a) (hb : 0 < b) (hab : Coprime a b)
    (K x : ℕ) (F : ℕ → ℂ) :
    ∑ t ∈ fiber K x (a*b), F t =
      ∑ u ∈ fiber (K*b) x a, ∑ v ∈ fiber (K*a) x b, F (pack a b (u,v)) := by
  rw [← sum_product']
  symm
  have h := pack_bij ha hb hab
  refine sum_bij (fun p _ => pack a b p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    simp only [mem_product, fiber, mem_filter] at hp
    exact mem_filter.mpr ⟨h.1 (mem_product.mpr ⟨hp.1.1,hp.2.1⟩),
      (pack_test a b K x p).mpr ⟨hp.1.2,hp.2.2⟩⟩
  · intro p hp q hq
    simp only [mem_product, fiber, mem_filter] at hp hq
    exact h.2.1 (mem_product.mpr ⟨hp.1.1,hp.2.1⟩) (mem_product.mpr ⟨hq.1.1,hq.2.1⟩)
  · intro t ht
    obtain ⟨ht, he⟩ := mem_filter.mp ht
    obtain ⟨p,hp,rfl⟩ := h.2.2 ht
    obtain ⟨hl,hr⟩ := (pack_test a b K x p).mp he
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    exact ⟨p,mem_product.mpr ⟨mem_filter.mpr ⟨hu,hl⟩, mem_filter.mpr ⟨hv,hr⟩⟩,rfl⟩

theorem fiber_card_mul (ha : 0 < a) (hb : 0 < b) (hab : Coprime a b)
    (K x : ℕ) :
    #(fiber K x (a*b)) = #(fiber (K*b) x a) * #(fiber (K*a) x b) := by
  have h := fiber_product ha hb hab K x (fun _ => (1 : ℂ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h


theorem prime_fiber {p : ℕ} (hp : p.Prime) (hx : Coprime x p)
    (hr : Coprime r p) (hz : IsPrimitiveRoot z p) (K : ℕ) :
    #(fiber K x p) = (if p ∣ K then p else p-1) ∧
      ‖∑ t ∈ fiber K x p, z^(r*t)‖ ≤ 1 := by
  have ht : (∑ t ∈ range p, z^(r*t)) = 0 := by
    simp_rw [pow_mul]
    exact (hz.pow_of_coprime r hr).geom_sum_eq_zero hp.one_lt
  by_cases h : p ∣ K
  · have he : fiber K x p = range p := by
      ext t
      have hh := (Nat.dvd_add_iff_left (m := x) (dvd_mul_of_dvd_left h t : p ∣ K*t)).not
      simp only [fiber, mem_filter, and_iff_left_iff_imp]
      intro _
      exact (hp.coprime_iff_not_dvd.mpr (hh.mp (hp.coprime_iff_not_dvd.mp hx.symm))).symm
    simp [he, h, ht]
  have hu := hp.coprime_iff_not_dvd.mpr h
  have hm : Set.MapsTo (fun i => (x+K*i)%p) (range p) (range p) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hp.pos)
  have hin : Set.InjOn (fun i => (x+K*i)%p) (range p) := by
    intro i hi j hj e
    exact (Nat.ModEq.cancel_left_of_coprime hu
      (Nat.ModEq.add_left_cancel' x e)).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)
  obtain ⟨u, hu', he⟩ := surjOn_of_injOn_of_card_le _ hm hin le_rfl
    (show 0 ∈ (range p : Finset ℕ) from mem_range.mpr hp.pos)
  have hs : fiber K x p = (range p).erase u := by
    ext t
    rw [fiber, mem_filter, mem_erase, and_comm, Nat.coprime_comm,
      hp.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
    apply and_congr_left
    intro ht'
    exact not_congr ⟨fun e => hin ht' hu' (e.trans he.symm), fun e => e.symm ▸ he⟩
  rw [hs, card_erase_of_mem hu', card_range, ite_eq_right h]
  refine ⟨rfl, ?_⟩
  have hsum := sum_erase_add (range p) (fun t => z^(r*t)) hu'
  rw [ht, ← eq_neg_iff_add_eq_zero] at hsum
  rw [hsum, norm_neg, root_norm hp.pos hz]

theorem fiber_sum_mul (ha : 0 < a) (hb : 0 < b) (hab : Coprime a b)
    (hz : IsPrimitiveRoot z (a*b)) (K x r : ℕ) :
    ∑ t ∈ fiber K x (a*b), z^(r*t) =
      (∑ u ∈ fiber (K*b) x a, (z^b)^(r*u)) * ∑ v ∈ fiber (K*a) x b, (z^a)^(r*v) := by
  rw [fiber_product ha hb hab, sum_mul]
  refine sum_congr rfl (fun u _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun v _ => ?_)
  rw [← pow_mul, ← pow_mul, ← pow_add]
  rw [show b * (r*u) + a * (r*v) = r*(b*u+a*v) by ring]
  exact root_congr hz ((Nat.mod_modEq (b*u+a*v) (a*b)).mul_left r)

theorem fiber_bound (hd : 0 < d) (hsq : Squarefree d) (hx : Coprime x d)
    (hr : Coprime r d) (hz : IsPrimitiveRoot z d) (K : ℕ) :
    d.totient ≤ #(fiber K x d) ∧ ‖∑ t ∈ fiber K x d, z^(r*t)‖ ≤ 1 := by
  induction d using Nat.recOnPosPrimePosCoprime generalizing z K with
  | zero => omega
  | one => simp [fiber]
  | prime_pow p k hp hk =>
    obtain ⟨_, rfl⟩ := (Nat.squarefree_pow_iff hp.ne_one hk.ne').mp hsq
    simp only [pow_one] at *
    obtain ⟨hc, hu⟩ := prime_fiber hp hx hr hz K
    exact ⟨by rw [hc, Nat.totient_prime hp]; split <;> omega, hu⟩
  | coprime a b ha hb hab ia ib =>
    have ap : 0 < a := by omega
    have bp : 0 < b := by omega
    obtain ⟨_, sa, sb⟩ := Nat.squarefree_mul_iff.mp hsq
    obtain ⟨xa, xb⟩ := Nat.coprime_mul_iff_right.mp hx
    obtain ⟨ra, rb⟩ := Nat.coprime_mul_iff_right.mp hr
    obtain ⟨ca, na⟩ := ia ap sa xa ra (hz.pow hd (mul_comm a b)) (K*b)
    obtain ⟨cb, nb⟩ := ib bp sb xb rb (hz.pow hd rfl) (K*a)
    rw [Nat.totient_mul hab, fiber_card_mul ap bp hab, fiber_sum_mul ap bp hab hz, norm_mul]
    exact ⟨Nat.mul_le_mul ca cb, (mul_le_of_le_one_right (norm_nonneg _) nb).trans na⟩


/-- Unnormalized projection coefficient, with the constant phase removed.
Write D = a*b, g = h*a, m = K*h*D, l = K*b. The parameter r in this
statement denotes the difference of the two phases in the paper. -/
theorem phase_split {h : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Coprime a b)
    (hc : Coprime c b) (hg : Coprime (h*a) b) (hz : IsPrimitiveRoot z (a*b))
    (hs : s*(c*(h*a)) ≡ r [MOD b]) (K x : ℕ) (f : ℕ → ℂ) :
    (∑ t ∈ fiber (K*h) x (a*b),
      z^(r*t) * f ((c*(x + K*h*t))%(K*b))) =
    (∑ u ∈ fiber (K*h*b) x a, (z^b)^(r*u)) *
      ∑ v ∈ fiber K (c*x) b, (z^a)^(s*v) * f ((c*x+K*v)%(K*b)) := by
  rw [fiber_product ha hb hab, ← fiber_perm hb hc hg K x, sum_mul]
  refine sum_congr rfl (fun u _ => ?_)
  rw [mul_sum, mul_assoc K h a]
  refine sum_congr rfl (fun v _ => ?_)
  have hv := pack_right a b (u,v)
  have harg : c*(x + K*h*pack a b (u,v)) ≡
      c*x + K*(c*(h*a)*v%b) [MOD K*b] := by
    have hx := (hv.mul_left (c*h)).trans (show c*h*(a*v) ≡ c*(h*a)*v [MOD b] by ring_nf; rfl)
    have hy := hx.trans (Nat.mod_modEq _ _).symm
    rw [show c*(x+K*h*pack a b (u,v)) = c*x + K*(c*h*pack a b (u,v)) by ring]
    exact (hy.mul_left' K).add_left _
  have hh : (z^a)^(s*(c*(h*a)*v%b)) = (z^a)^(r*v) := by
    refine root_congr (hz.pow (by positivity) rfl) ?_
    refine ((Nat.mod_modEq _ _).mul_left s).trans ?_
    rw [← mul_assoc]
    exact hs.mul_right v
  rw [show c*(x + K*h*pack a b (u,v))%(K*b) =
    (c*x + K*(c*(h*a)*v%b))%(K*b) from harg, hh, ← mul_assoc ((z^b)^(r*u))]
  congr 1
  rw [← pow_mul, ← pow_mul, ← pow_add,
    show b * (r*u) + a * (r*v) = r*(b*u+a*v) by ring]
  exact root_congr hz ((Nat.mod_modEq (b*u+a*v) (a*b)).mul_left r)

theorem fiber_card_perm {g : ℕ} (hd : 0 < d) (hc : Coprime c d) (hg : Coprime g d)
    (K x : ℕ) : #(fiber (K*g) x d) = #(fiber K (c*x) d) := by
  have he := fiber_perm hd hc hg K x (fun _ => (1 : ℂ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at he
  exact_mod_cast he


def factor (z : ℂ) (r K x a : ℕ) : ℂ :=
  (∑ u ∈ fiber K x a, z^(r*u)) / (#(fiber K x a) : ℂ)

/-- The coefficient in (3.6) is bounded even when 2 divides a. -/
theorem factor_bound (ha : 0 < a) (hsq : Squarefree a) (hx : Coprime x a)
    (hr : Coprime r a) (hz : IsPrimitiveRoot z a) (K : ℕ) :
    ‖factor z r K x a‖ ≤ 1 / (a.totient : ℝ) := by
  obtain ⟨hc, hu⟩ := fiber_bound ha hsq hx hr hz K
  have hp : (0 : ℝ) < a.totient := by exact_mod_cast Nat.totient_pos.mpr ha
  rw [factor, norm_div, Complex.norm_natCast]
  exact div_le_div₀ (by norm_num) hu hp (by exact_mod_cast hc)

theorem factor_one (z : ℂ) (r K x : ℕ) :
    factor z r K x 1 = 1 := by
  simp [factor, fiber]

/-- Normalized phase identity at a given x. We remove the common phase
of unit modulus before projection, so r is the net frequency on lifts,
and z is the root of order D = a*b. The factor has modulus ≤ 1/φ(a). -/
theorem phase_pull {h : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Coprime a b)
    (hc : Coprime c b) (hg : Coprime (h*a) b) (hz : IsPrimitiveRoot z (a*b))
    (hs : s*(c*(h*a)) ≡ r [MOD b]) (K x : ℕ) (f : ℕ → ℂ) :
    (∑ t ∈ fiber (K*h) x (a*b), z^(r*t) * f (c*(x + K*h*t)%(K*b))) /
       (#(fiber (K*h) x (a*b)) : ℂ) =
    factor (z^b) r (K*h*b) x a *
      ((∑ v ∈ fiber K (c*x) b, (z^a)^(s*v) * f ((c*x+K*v)%(K*b))) /
        (#(fiber K (c*x) b) : ℂ)) := by
  rw [phase_split ha hb hab hc hg hz hs, fiber_card_mul ha hb hab, mul_assoc K h a,
    fiber_card_perm hb hc hg, Nat.cast_mul, factor, div_mul_div_comm]


/-- Uniqueness of a residue of the digit in the large-D₂ alternative of
Lemma 3.3. Here u represents 1-r and s is the required phase. -/
theorem digit_unique {u : ℕ} (hu : Coprime u d)
    (ha : s*a ≡ u [MOD d]) (hb : s*b ≡ u [MOD d]) : a ≡ b [MOD d] := by
  have hc : Coprime (s*a) d := ha.gcd_eq.trans hu
  exact Nat.ModEq.cancel_left_of_coprime
    (Nat.coprime_mul_iff_left.mp hc).1.symm (ha.trans hb.symm)

/-- A phase on all lifts which has the same frequency as the vector on
one side of the inner product can be inserted on the other side. -/
theorem insert_projection (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (T : Finset ℕ) (ht : 0 < #T) (F : ℕ → ℂ) (v : ℂ) (r : ℕ) :
    ∑ t ∈ T, conj (v * conj (z^(r*t))) * F t =
    ∑ t ∈ T, conj (v * conj (z^(r*t))) *
              (conj (z^(r*t)) * (coeff z F T r / (#T : ℂ))) := by
  simp only [map_mul, starRingEnd_self_apply]
  have hh (t : ℕ) : conj v * z^(r*t) * (conj (z^(r*t)) * (coeff z F T r / (#T : ℂ))) =
      conj v * (coeff z F T r / (#T : ℂ)) := by
    rw [← mul_assoc, mul_assoc (conj v), mul_star, root_norm hd hz]
    simp
  simp only [hh, sum_const, nsmul_eq_mul, mul_assoc, ← mul_sum]
  unfold coeff
  field_simp
  exact (mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr ht.ne')).symm

end
end PierceResidues.Lifts
