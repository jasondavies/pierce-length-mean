module

public import PierceFourier
public import PierceLow

/-!
# Twisted projection on the unit groups

This module studies Lemma 3.2 by splitting the reduction kernel into two
commuting subgroups. It gives an alternative to choosing coordinates at
each prime.
-/

@[expose] public section

namespace PierceResidues.Fourier

open Finset ZMod AddChar
open scoped ComplexConjugate
noncomputable section

section PhaseSum
variable {a d : ℕ} [NeZero a]

/-- Every proper divisor term in the Möbius expansion vanishes by
translation by the divisor, even when the modulus is not squarefree. -/
theorem affine_vanish (h : d ∣ a) (hne : d ≠ a) (b : ℕ)
    (w : ZMod a) (hw : IsUnit w) :
    ∑ i : ZMod a, (if d ∣ 1 + b*i.val then stdAddChar (i*w) else 0) = 0 := by
  have hn : stdAddChar ((d : ZMod a)*w) ≠ 1 := by
    intro he
    have h0 := ZMod.injective_stdAddChar (he.trans (map_zero_eq_one _).symm)
    have hd : (d : ZMod a) = 0 := hw.mul_right_cancel (h0.trans (zero_mul w).symm)
    exact hne (Nat.dvd_antisymm h ((ZMod.natCast_eq_zero_iff d a).mp hd))
  apply eq_zero_of_mul_eq_self_left hn
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft (d : ZMod a)) _ _ fun i => ?_
  have he : (d ∣ 1 + b * ((d:ZMod a)+i).val) ↔ d ∣ 1 + b*i.val := by
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_val,
      ← ZMod.castHom_apply (h := h) (R := ZMod d), map_add, map_natCast,
      ZMod.natCast_self, zero_add]
  simp only [Equiv.coe_addLeft, he, mul_ite, mul_zero, ← map_add_eq_mul, add_mul]

/-- The residual congruence has at most one solution. -/
theorem affine_last (b : ℕ) (w : ZMod a) :
    ‖∑ i : ZMod a, (if a ∣ 1 + b*i.val then stdAddChar (i*w) else 0)‖ ≤ 1 := by
  by_cases he : ∃ i : ZMod a, a ∣ 1 + b*i.val
  · obtain ⟨i,hi⟩ := he
    have hg (j : ZMod a) (hj : a ∣ 1 + b*j.val) : (b:ZMod a)*j = -1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
        ZMod.natCast_zmod_val] at hj
      exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hj)
    have hu : IsUnit (b:ZMod a) :=
      isUnit_of_mul_isUnit_left (show IsUnit ((b:ZMod a) * i) by rw [hg i hi]; exact isUnit_one.neg)
    rw [Finset.sum_eq_single i, ite_eq_left hi, char_norm]
    · intro j _ hj
      exact ite_eq_right fun h => hj (hu.mul_left_cancel ((hg j h).trans (hg i hi).symm))
    · simp
  · push Not at he
    simp [he]

/-- Sum of a primitive phase over the indices of the unit lifts. -/
theorem affine_bound (b : ℕ) (w : ZMod a) (hw : IsUnit w) :
    ‖∑ i : ZMod a, (if (1 + b*i.val).Coprime a then stdAddChar (i*w) else 0)‖ ≤ 1 := by
  have he (i : ZMod a) :
      (if (1 + b*i.val).Coprime a then stdAddChar (i*w) else 0) =
      ∑ d ∈ a.divisors, (ArithmeticFunction.moebius d : ℂ) *
        (if d ∣ 1 + b*i.val then stdAddChar (i*w) else 0) := by
    simpa only [sum_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_zero] using
      congrArg (· * stdAddChar (i*w)) (unit_expansion (NeZero.pos a) (1+b*i.val))
  simp_rw [he]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single a]
  · rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast
      ArithmeticFunction.abs_moebius_le_one)).trans (affine_last _ _)
  · intro d hd hne
    rw [affine_vanish (Nat.mem_divisors.mp hd).1 hne b w hw, mul_zero]
  · simp [NeZero.ne a]

end PhaseSum

section Indices
variable {a b m : ℕ} [NeZero a] [NeZero b] [NeZero m]

omit [NeZero a] in
theorem index_eq (h : b ∣ m) (hm : m = a*b) (t : (unitsMap h).ker) :
    t.val.val = ((1+b*kernelIndex h t : ℕ) : ZMod m) := by
  rw [Nat.cast_add, Nat.cast_one, ← (kernel_param h hm t).2, add_sub_cancel]

theorem index_unit (h : b ∣ m) (hm : m = a*b) (i : ZMod a) :
    (1+b*i.val).Coprime a ↔ ∃ t : (unitsMap h).ker, (kernelIndex h t : ZMod a) = i := by
  have hb : (1+b*i.val).Coprime b := by
    rw [Nat.coprime_add_mul_left_left]; exact Nat.coprime_one_left _
  have he : (1+b*i.val).Coprime a ↔ IsUnit (((1+b*i.val : ℕ) : ZMod m)) := by
    rw [ZMod.isUnit_iff_coprime, hm, Nat.coprime_mul_iff_right, and_iff_left hb]
  rw [he]
  constructor
  · rintro ⟨u,hu⟩
    have hu' : u ∈ (unitsMap h).ker := by
      apply MonoidHom.mem_ker.mpr
      apply Units.ext
      rw [unitsMap_val, hu, ← ZMod.castHom_apply (h := h) (R := ZMod b)]
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        Nat.cast_one, Units.val_one]
    let t : (unitsMap h).ker := ⟨u,hu'⟩
    have hc : ((b * kernelIndex h t : ℕ) : ZMod m) = ↑(b*i.val) := by
      rw [← (kernel_param h hm t).2, show t.val.val = _ from hu, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_left]
    rw [ZMod.natCast_eq_natCast_iff] at hc
    have hc' : b * kernelIndex h t ≡ b * i.val [MOD b*a] := by
      rw [Nat.mul_comm b a, ← hm]; exact hc
    have hg := Nat.ModEq.mul_left_cancel' (NeZero.ne b) hc'
    exact ⟨t, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hg |>.trans (natCast_zmod_val i)⟩
  · rintro ⟨t,rfl⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (kernel_param h hm t).1, ← index_eq h hm t]
    exact Units.isUnit _

theorem index_sum (h : b ∣ m) (hm : m = a*b) (w : ZMod a) (hw : IsUnit w) :
    ‖∑ t : (unitsMap h).ker, stdAddChar ((kernelIndex h t : ZMod a)*w)‖ ≤ 1 := by
  have hin : Function.Injective (fun t : (unitsMap h).ker => (kernelIndex h t : ZMod a)) := by
    intro t u he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (kernel_param h hm t).1,
      Nat.mod_eq_of_lt (kernel_param h hm u).1] at hv
    exact kernel_injection h hm hv
  refine le_trans (le_of_eq (congrArg norm ?_)) (affine_bound b w hw)
  refine Fintype.sum_of_injective _ hin _ _ ?_ ?_
  · intro i hi
    exact ite_eq_right (mt (index_unit h hm i).mp hi)
  · intro t
    exact (ite_eq_left ((index_unit h hm _).mpr ⟨t,rfl⟩)).symm

/-- The constant lost when the lifted function forgets the a-coordinate. -/
def amplitude (h : b ∣ m) (r q : ℕ) (x : (ZMod m)ˣ) :=
  (∑ t : (unitsMap h).ker, stdAddChar (((r:ZMod m)-(q : ZMod m))*((t.val*x).val-x.val))) /
    (Nat.card (unitsMap h).ker : ℂ)

theorem amplitude_bound (h : b ∣ m) (hm : m = a*b) (r q : ℕ) (x : (ZMod m)ˣ)
    (hr : IsUnit ((r:ZMod a)-(q : ZMod a))) : ‖amplitude h r q x‖ ≤ 1 / (a.totient : ℝ) := by
  have ham : a ∣ m := by rw [hm]; exact Nat.dvd_mul_right _ _
  have hx : IsUnit (x.val.cast : ZMod a) := by
    rw [← unitsMap_val ham]
    exact Units.isUnit _
  have hp : (0:ℝ) < a.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos a)
  rw [amplitude, norm_div, Complex.norm_natCast]
  refine div_le_div₀ (by positivity) ?_ hp (Nat.cast_le.mpr (kernel_size h hm))
  refine le_trans (le_of_eq (congrArg norm ?_)) (index_sum h hm _ (hx.mul hr))
  refine sum_congr rfl fun t _ => ?_
  rw [sub_mul, sub_eq_add_neg, map_add_eq_mul, AddChar.map_neg_eq_conj,
    phase_reduce h hm, phase_reduce h hm, ← AddChar.map_neg_eq_conj, ← map_add_eq_mul,
    ← sub_eq_add_neg, ← mul_sub, mul_assoc]

theorem amplitude_one (h : b ∣ m) (hm : m = 1*b) (r q : ℕ) (x : (ZMod m)ˣ) :
    amplitude h r q x = 1 := by
  have hp : (Nat.card (unitsMap h).ker : ℂ) ≠ 0 :=
    by exact_mod_cast (Nat.card_pos (α := (unitsMap h).ker)).ne'
  have ht (t : (unitsMap h).ker) : t.val = 1 := by
    apply Units.ext
    rw [index_eq h hm, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (kernel_param h hm t).1)]
    simp
  simp only [amplitude, ht, one_mul, sub_self, mul_zero, map_zero_eq_one,
    sum_const, card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, div_self hp]

end Indices

section Split
variable {m a b k l g : ℕ}

/-- Multiplying the lower modulus by a factor coprime to b preserves
the relative totient of the b-step. -/
theorem relative_phi [NeZero b] [NeZero k] [NeZero g] (h : g.Coprime b) :
    (b*(g*k)).totient * k.totient = (b*k).totient * (g*k).totient := by
  have hd : 0 < (b.gcd k).totient :=
    Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left k (NeZero.pos b))
  apply Nat.eq_of_mul_eq_mul_left hd
  have h1 := Nat.totient_gcd_mul_totient_mul b (g*k)
  rw [h.gcd_mul_left_cancel_right k] at h1
  rw [← mul_assoc, h1, ← mul_assoc (b.gcd k).totient,
    Nat.totient_gcd_mul_totient_mul]
  ring

variable [NeZero m] [NeZero k] [NeZero l]
theorem ker_card (h : k ∣ m) :
    Nat.card (unitsMap h).ker * k.totient = m.totient := by
  have he := Subgroup.card_ker_mul_card_of_surjective (unitsMap_surjective h)
  rw [Nat.card_eq_fintype_card (α := (ZMod m)ˣ), Nat.card_eq_fintype_card (α := (ZMod k)ˣ),
    card_units_eq_totient, card_units_eq_totient] at he
  exact he

variable [NeZero g] [NeZero b]
theorem relative_kernel (hl : k ∣ l) (hm : g*k ∣ m) (he : l = b*k) (he' : m = b*(g*k))
    (h : g.Coprime b) :
    Nat.card (unitsMap hm).ker = Nat.card (unitsMap hl).ker := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.mpr (NeZero.pos (g*k)))
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (NeZero.pos k))
  rw [ker_card hm, ← mul_assoc, mul_comm k.totient (Nat.card _), ker_card hl,
    he', he, mul_comm k.totient]
  exact relative_phi h

omit [NeZero m] [NeZero k] [NeZero l] in
theorem reduce_twice (h : l ∣ m) (d : k ∣ l) (x : (ZMod m)ˣ) :
    unitsMap d (unitsMap h x) = unitsMap (d.trans h) x :=
  DFunLike.congr_fun (ZMod.unitsMap_comp d h) x

omit [NeZero m] [NeZero k] [NeZero l] in
theorem forget (h : l ∣ m) (d : k ∣ l) (t : (unitsMap h).ker) :
    unitsMap (d.trans h) t.val = 1 := by
  rw [← reduce_twice h d, MonoidHom.mem_ker.mp t.property, map_one]

omit [NeZero k] [NeZero l] in
theorem two_reductions (h : l ∣ m) (d : k ∣ m) (hkl : k.lcm l = m)
    (x y : (ZMod m)ˣ) (hx : unitsMap h x = unitsMap h y) (hy : unitsMap d x = unitsMap d y) :
    x = y := by
  have hz {e : ℕ} (he : e ∣ m) (ha : unitsMap he x = unitsMap he y) :
      e ∣ (x.val-y.val).val := by
    rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_val, ← ZMod.castHom_apply (h := he)
      (R := ZMod e), map_sub, sub_eq_zero, castHom_apply, castHom_apply,
      ← unitsMap_val he, ← unitsMap_val he, ha]
  have hd := Nat.lcm_dvd (hz d hy) (hz h hx)
  have hd' : m ∣ (x.val-y.val).val := hkl ▸ hd
  apply Units.ext
  rw [← sub_eq_zero, ← ZMod.natCast_zmod_val (x.val-y.val), ZMod.natCast_eq_zero_iff]
  exact hd'

/-- Reduce the b-part of the kernel into the lower unit group. -/
def down (h : l ∣ m) (d : k ∣ l) (v : g*k ∣ m) (t : (unitsMap v).ker) :
    (unitsMap d).ker :=
  ⟨unitsMap h t.val, MonoidHom.mem_ker.mpr (by
    rw [reduce_twice h d]
    exact forget v (Nat.dvd_mul_left k g) t)⟩

theorem down_bijective (h : l ∣ m) (d : k ∣ l) (v : g*k ∣ m)
    (he : l = b*k) (he' : m = b*(g*k)) (hp : g.Coprime b) :
    Function.Bijective (down h d v) := by
  rw [Fintype.bijective_iff_injective_and_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, relative_kernel d v he he' hp]
  refine ⟨?_, rfl⟩
  have hl : (g*k).lcm l = m := by
    rw [he, he', Nat.mul_comm g k, Nat.mul_comm b k, Nat.lcm_mul_left, hp.lcm_eq_mul]
    ring
  intro t u ht
  exact Subtype.ext (two_reductions h v hl t.val u.val (congrArg Subtype.val ht)
    ((MonoidHom.mem_ker.mp t.property).trans (MonoidHom.mem_ker.mp u.property).symm))

variable [NeZero a]

/-- Simultaneous movement in each of two coprime kernel directions. -/
def joinKernel (h : k ∣ m) (u : b*k ∣ m) (v : a*k ∣ m)
    (x : (unitsMap u).ker × (unitsMap v).ker) : (unitsMap h).ker :=
  ⟨x.1.val * x.2.val, MonoidHom.mem_ker.mpr (by
    rw [map_mul, forget u (Nat.dvd_mul_left k b), forget v (Nat.dvd_mul_left k a), one_mul])⟩

theorem join_bijective (h : k ∣ m) (u : b*k ∣ m) (v : a*k ∣ m)
    (hm : m = b*(a*k)) (hp : a.Coprime b) :
    Function.Bijective (joinKernel h u v) := by
  have hl : (a*k).lcm (b*k) = m := by
    rw [hm, Nat.mul_comm a k, Nat.mul_comm b k, Nat.lcm_mul_left, hp.lcm_eq_mul]
    ring
  rw [Fintype.bijective_iff_injective_and_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, Nat.card_prod]
  constructor
  · rintro ⟨r,s⟩ ⟨t,w⟩ he
    have hg : r.val * s.val = t.val * w.val := congrArg Subtype.val he
    have ha := congrArg (unitsMap v) hg
    rw [map_mul, map_mul, MonoidHom.mem_ker.mp s.property, MonoidHom.mem_ker.mp w.property,
      mul_one, mul_one] at ha
    have hr := two_reductions u v hl r.val t.val
      ((MonoidHom.mem_ker.mp r.property).trans (MonoidHom.mem_ker.mp t.property).symm) ha
    rw [hr] at hg
    exact Prod.ext (Subtype.ext hr) (Subtype.ext (mul_left_cancel hg))
  · apply Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.mpr (NeZero.pos k))
    rw [mul_assoc, relative_kernel (Nat.dvd_mul_left k b) v rfl hm hp, ker_card, ker_card,
      ker_card]
end Split

section Transport

variable {m a b l g k : ℕ} [NeZero m] [NeZero a] [NeZero b] [NeZero l]
    [NeZero g] [NeZero k]

omit [NeZero l] in
theorem phase_scale (hm : m = b*l) (z : ZMod m) :
    stdAddChar ((l:ZMod m)*z) = stdAddChar (z.cast : ZMod b) := by
  rw [← natCast_zmod_val z, ← Nat.cast_mul, natCast_zmod_val z, ← ZMod.natCast_val z,
    stdAddChar_apply, stdAddChar_apply, toCircle_natCast, toCircle_natCast]
  congr 1
  rw [div_eq_div_iff (by exact_mod_cast NeZero.ne m) (by exact_mod_cast NeZero.ne b)]
  rw [show (m:ℂ) = (b:ℂ)*l by exact_mod_cast hm, Nat.cast_mul]
  ring

/-- The two kernel increments have product zero in the ambient ring. -/
theorem disjoint_steps (u : b*k ∣ m) (v : a*k ∣ m) (hm : m = b*(a*k))
    (t : (unitsMap u).ker) (s : (unitsMap v).ker) :
    (t.val.val-1) * (s.val.val-1) = 0 := by
  have hm' : m = a*(b*k) := by rw [hm]; ring
  rw [(kernel_param u hm' t).2, (kernel_param v hm s).2, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff]
  refine ⟨k*kernelIndex u t*kernelIndex v s, ?_⟩
  calc
    _ = b * (a*k) * (k * kernelIndex u t * kernelIndex v s) := by ring
    _ = _ := congrArg (· * _) hm.symm

theorem phase_transport (h : l ∣ m) (v : g*k ∣ m) (hl : l = b*k) (hm : m = b*(g*k))
    (t : (unitsMap v).ker) (x : (ZMod m)ˣ) (c : (ZMod l)ˣ) (r q s : ℕ)
    (hs : (s:ZMod b) * (c.val.cast : ZMod b) * (g:ZMod b) = (r:ZMod b) - (q:ZMod b)) :
    stdAddChar (((r:ZMod m)-(q:ZMod m))*((t.val*x).val-x.val)) =
      stdAddChar ((s:ZMod l)*((unitsMap h t.val * (c*unitsMap h x)).val-(c*unitsMap h x).val)) := by
  have hbl : b ∣ l := by rw [hl]; exact Nat.dvd_mul_right _ _
  let z := (kernelIndex v t : ZMod m)*x.val
  have hx : (t.val*x).val-x.val = (g:ZMod m)*(k:ZMod m)*z := by
    rw [Units.val_mul, ← sub_one_mul, (kernel_param v hm t).2, Nat.cast_mul, Nat.cast_mul,
      mul_assoc]
  have hy : (unitsMap h t.val * (c*unitsMap h x)).val-(c*unitsMap h x).val =
      c.val * (ZMod.castHom h (ZMod l)) ((t.val*x).val-x.val) := by
    simp only [map_sub, ZMod.castHom_apply, ← unitsMap_val h, map_mul]
    simp only [Units.val_mul]
    ring
  rw [hy, hx, show ((r:ZMod m)-(q:ZMod m)) * ((g:ZMod m)*k*z) =
        ((g*k:ℕ):ZMod m)*(((r:ZMod m)-(q:ZMod m))*z) by simp only [Nat.cast_mul]; ring,
    phase_scale hm]
  simp only [map_mul, map_natCast]
  rw [show (s:ZMod l) * (c.val * ((g:ZMod l)*k*(castHom h (ZMod l) z))) =
        (k:ZMod l)*((s:ZMod l)*c.val*g*castHom h (ZMod l) z) by ring,
    phase_scale hl, ← castHom_apply (h := hbl.trans h) (R := ZMod b),
    ← castHom_apply (h := hbl) (R := ZMod b)]
  simp only [map_mul, map_sub, map_natCast, ← RingHom.comp_apply,
    ZMod.castHom_comp, ← hs]
  rfl

end Transport

section Pull
variable {m a b l g k H z : ℕ} [NeZero m] [NeZero a] [NeZero b] [NeZero l]
    [NeZero g] [NeZero k] [NeZero H]

def twisted (h : l ∣ m) (c : (ZMod l)ˣ) (q : ℕ) (f : (ZMod l)ˣ → ℂ) (x : (ZMod m)ˣ) :=
  stdAddChar (-((q:ZMod m)*x.val)) * f (c * unitsMap h x)

/-- The part of the phase contributed by the surviving coordinates. -/
def remaining (h : l ∣ m) (v : z ∣ m) (c : (ZMod l)ˣ) (r q : ℕ)
    (f : (ZMod l)ˣ → ℂ) (x : (ZMod m)ˣ) :=
  (∑ t : (unitsMap v).ker, stdAddChar (((r:ZMod m)-(q:ZMod m))*((t.val*x).val-x.val)) *
    f (c * unitsMap h (t.val*x))) / (Nat.card (unitsMap v).ker : ℂ)

theorem remaining_eq (h : l ∣ m) (d : k ∣ l) (v : z ∣ m) (hl : l = b*k)
    (hm : m = b*z) (hz : z = g*k) (hp : g.Coprime b)
    (x : (ZMod m)ˣ) (c : (ZMod l)ˣ) (r q s : ℕ)
    (hs : (s:ZMod b) * (c.val.cast : ZMod b) * (g:ZMod b) = (r:ZMod b) - (q:ZMod b))
    (f : (ZMod l)ˣ → ℂ) :
    remaining h v c r q f x = fiberProj d s f (c * unitsMap h x) := by
  subst z
  rw [remaining, fiberProj, relative_kernel d v hl hm hp]
  refine congrArg (· / (Nat.card (unitsMap d).ker : ℂ))
    (Fintype.sum_bijective _ (down_bijective h d v hl hm hp) _ _ ?_)
  intro t
  rw [phase_transport h v hl hm t x c r q s hs, map_mul (unitsMap h), mul_left_comm c]
  rfl

omit [NeZero l] in
theorem split_eq (h : l ∣ m) (e : H ∣ m) (u : b*H ∣ m) (v : a*H ∣ m)
    (hm : m = b*(a*H)) (hp : a.Coprime b) (hl : l ∣ b*H)
    (x : (ZMod m)ˣ) (c : (ZMod l)ˣ) (r q : ℕ) (f : (ZMod l)ˣ → ℂ) :
    fiberProj e r (twisted h c q f) x =
    stdAddChar (-((q:ZMod m)*x.val)) * amplitude u r q x * remaining h v c r q f x := by
  have hb := join_bijective e u v hm hp
  have hc := Fintype.card_congr (Equiv.ofBijective _ hb)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod] at hc
  rw [fiberProj, amplitude, remaining, ← hc, Nat.cast_mul, ← mul_div_assoc (stdAddChar _),
    div_mul_div_comm, mul_sum _ _ (stdAddChar _), sum_mul_sum, ← Fintype.sum_prod_type']
  symm
  refine congrArg (· / ((Nat.card (unitsMap u).ker : ℂ) * Nat.card (unitsMap v).ker))
    (Fintype.sum_bijective _ hb _ _ ?_)
  rintro ⟨t,w⟩
  have he : unitsMap h t.val = 1 := forget u hl t
  have hj : (joinKernel e u v (t,w)).val = t.val*w.val := rfl
  simp only [hj, twisted, map_mul, he, one_mul, ← mul_assoc, ← map_add_eq_mul]
  have hd := disjoint_steps u v hm t w
  simp only [Units.val_mul]
  congr 2
  linear_combination ((q:ZMod m)-(r:ZMod m))*x.val*hd

end Pull

section Lemma
variable {m a b g l D : ℕ} [NeZero m] [NeZero l] [NeZero g]

omit [NeZero m] [NeZero l] in
/-- Arithmetic for D₁ = (D,g), D₂ = D/D₁. -/
theorem split_dvd (hm : m = g*l) (hd : D ∣ m) (sf : Squarefree D)
    (ha : a = D.gcd g) (hb : b = D/a) :
    a ∣ g ∧ D = a*b ∧ g.Coprime b ∧ b ∣ l := by
  have haD : a ∣ D := ha ▸ Nat.gcd_dvd_left _ _
  have hag : a ∣ g := ha ▸ Nat.gcd_dvd_right _ _
  have hd' : D = a*b := by rw [hb, Nat.mul_div_cancel' haD]
  have hp : a.Coprime b := Nat.coprime_of_squarefree_mul (hd' ▸ sf)
  have hq : b.Coprime (g/a) := by
    rw [hb, ha]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right D (NeZero.pos g))
  have hc := hp.mul_left hq.symm
  rw [Nat.mul_div_cancel' hag] at hc
  have hbD : b ∣ D := by rw [hd']; exact Nat.dvd_mul_left _ _
  exact ⟨hag, hd', hc, hc.symm.dvd_of_dvd_mul_left (hm ▸ hbD.trans hd)⟩

variable [NeZero a] [NeZero b]

/-- Lemma 3.2 on the original unit groups. All phases are given by
natural representatives. A single amplitude works for every f, c and s
satisfying the phase relation. -/
theorem unit_pull (h : l ∣ m) (hm : m = g*l) (hd : D ∣ m) (sf : Squarefree D)
    (ha : a = D.gcd g) (hb : b = D/a) (r q : ℕ)
    (hr : IsUnit ((r:ZMod a)-(q:ZMod a))) :
    ∃ A : (ZMod m)ˣ → ℂ, (∀ x, ‖A x‖ ≤ 1 / (a.totient : ℝ)) ∧
      (a = 1 → ∀ x, A x = 1) ∧
      ∀ (c : (ZMod l)ˣ) (s : ℕ),
        (s:ZMod b) * (c.val.cast : ZMod b) * (g:ZMod b) = (r:ZMod b) - (q:ZMod b) →
        ∀ (f : (ZMod l)ˣ → ℂ) (x : (ZMod m)ˣ),
          fiberProj (Nat.div_dvd_of_dvd hd) r (twisted h c q f) x =
          stdAddChar (-((q:ZMod m)*x.val)) * A x *
            fiberProj (Nat.div_dvd_of_dvd (split_dvd hm hd sf ha hb).2.2.2)
              s f (c * unitsMap h x) := by
  obtain ⟨hag,hD,hg,hbl⟩ := split_dvd hm hd sf ha hb
  let k := l/b
  let H := m/D
  have hk : k ∣ l := Nat.div_dvd_of_dvd hbl
  have hH : H ∣ m := Nat.div_dvd_of_dvd hd
  let _ : NeZero k := .of_pos (Nat.pos_of_dvd_of_pos hk (NeZero.pos l))
  let _ : NeZero H := .of_pos (Nat.pos_of_dvd_of_pos hH (NeZero.pos m))
  have hl : l = b*k := (Nat.mul_div_cancel' hbl).symm
  have he : m = b*(a*H) := by
    rw [← mul_assoc, Nat.mul_comm b a, ← hD]
    exact (Nat.mul_div_cancel' hd).symm
  have he' : m = a*(b*H) := by rw [he]; ring
  have hw : a*H = g*k := Nat.eq_of_mul_eq_mul_left (NeZero.pos b)
    (by rw [← he, hm, hl]; ring)
  have h1 : b*H ∣ m := he' ▸ Nat.dvd_mul_left _ _
  have h2 : a*H ∣ m := he ▸ Nat.dvd_mul_left _ _
  have h3 : l ∣ b*H := by
    have hi := Nat.mul_dvd_mul_right hag l
    rw [← hm, he'] at hi
    exact Nat.dvd_of_mul_dvd_mul_left (NeZero.pos a) hi
  refine ⟨amplitude h1 r q, fun x => amplitude_bound h1 he' r q x hr, ?_, ?_⟩
  · intro ho x
    exact amplitude_one h1 (by simpa only [ho, one_mul] using he') r q x
  · intro c s hs f x
    rw [split_eq h hH h1 h2 he (hg.coprime_dvd_left hag) h3 x c r q f,
      remaining_eq h hk h2 hl he hw hg x c r q s hs f]

end Lemma

section LiftNorm
variable {m l g a b D : ℕ} [NeZero m] [NeZero l] [NeZero g]

/-- Exact cost of a lift on counting measure. -/
theorem lift_norm (h : l ∣ m) (c : (ZMod l)ˣ) (f : (ZMod l)ˣ → ℂ) :
    (∑ x : (ZMod m)ˣ, ‖f (c * unitsMap h x)‖^2) =
      (Nat.card (unitsMap h).ker : ℝ) * ∑ y, ‖f y‖^2 := by
  have hm : (m.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  have hl : (l.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos l)).ne'
  have hc : (Nat.card (unitsMap h).ker : ℂ) * l.totient = m.totient :=
    by exact_mod_cast ker_card h
  have hr : (∑ y, ((‖f (c*y)‖^2 : ℝ) : ℂ)) = ∑ y, ((‖f y‖^2 : ℝ) : ℂ) :=
    Fintype.sum_equiv (Equiv.mulLeft c) _ _ fun _ => rfl
  have he := (div_eq_div_iff hm hl).mp (uniform_units h (fun y => ↑(‖f (c*y)‖^2 : ℝ)))
  rw [hr, ← hc, ← mul_assoc, mul_comm _ (Nat.card (unitsMap h).ker : ℂ)] at he
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  exact mul_right_cancel₀ hl he

theorem lift_bound (h : l ∣ m) (hm : m = g*l) :
    Nat.card (unitsMap h).ker ≤ g := by
  have he := Fintype.card_le_of_injective _ (kernel_index_mod h hm 1)
  rw [← Nat.card_eq_fintype_card, ZMod.card] at he
  exact he

variable [NeZero a] [NeZero b]

/-- Norm estimate in (3.8), allowing a general unit multiplier and twist. -/
theorem unit_lift_bound (h : l ∣ m) (hm : m = g*l) (hd : D ∣ m) (sf : Squarefree D)
    (ha : a = D.gcd g) (hb : b = D/a) (r q : ℕ)
    (hr : IsUnit ((r:ZMod a)-(q:ZMod a))) (c : (ZMod l)ˣ) (s : ℕ)
    (hs : (s:ZMod b) * (c.val.cast : ZMod b) * (g:ZMod b) = (r:ZMod b) - (q:ZMod b))
    (f : (ZMod l)ˣ → ℂ) :
    (∑ x, ‖fiberProj (Nat.div_dvd_of_dvd hd) r (twisted h c q f) x‖^2) ≤
      (g:ℝ) / (a.totient : ℝ)^2 *
       ∑ y, ‖fiberProj (Nat.div_dvd_of_dvd (split_dvd hm hd sf ha hb).2.2.2) s f y‖^2 := by
  obtain ⟨A,hA,_,he⟩ := unit_pull h hm hd sf ha hb r q hr
  let F := fiberProj (Nat.div_dvd_of_dvd (split_dvd hm hd sf ha hb).2.2.2) s f
  simp only [he c s hs f, norm_mul, char_norm, one_mul, mul_pow]
  have hu : (Nat.card (unitsMap h).ker : ℝ) ≤ g := by exact_mod_cast lift_bound h hm
  calc
    _ ≤ ∑ x, (1 / (a.totient : ℝ))^2 * ‖F (c * unitsMap h x)‖^2 := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact pow_le_pow_left₀ (norm_nonneg _) (hA x) _
    _ = ((Nat.card (unitsMap h).ker : ℝ) / (a.totient : ℝ)^2) * ∑ y, ‖F y‖^2 := by
      rw [← mul_sum, lift_norm h c F, div_pow, one_pow, ← mul_assoc, one_div, inv_mul_eq_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hu (sq_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _)

end LiftNorm

section Digit
variable {m l g a b D : ℕ} [NeZero m] [NeZero l] [NeZero g] [NeZero a] [NeZero b]

/-- The multiplier in the conductor block of the Pierce digit u. -/
def digitUnit (u : ℕ) (hg : g = u.gcd m) (hm : m = g*l) : (ZMod l)ˣ :=
  (show IsUnit (-((u/g : ℕ) : ZMod l)) from IsUnit.neg (by
    rw [ZMod.isUnit_iff_coprime]
    have hc : (u/g).Coprime (m/g) := by
      rw [hg]
      exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right u (NeZero.pos m))
    rwa [Nat.div_eq_of_eq_mul_right (NeZero.pos g) hm] at hc)).unit

omit [NeZero l] [NeZero a] [NeZero b] in
/-- The residue condition has a unique solution, including b = 1. -/
theorem digit_phase (u : ℕ) (hg : g = u.gcd m) (hm : m = g*l)
    (hd : D ∣ m) (sf : Squarefree D) (ha : a = D.gcd g) (hb : b = D/a)
    (r : ZMod b) :
    ∃! s : ZMod b, s * (u:ZMod b) = 1 - r := by
  have hp := (split_dvd hm hd sf ha hb).2.2.1
  have hc : (u/g).Coprime (m/g) := by
    rw [hg]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right u (NeZero.pos m))
  rw [Nat.div_eq_of_eq_mul_right (NeZero.pos g) hm] at hc
  have hu := hp.mul_left (hc.coprime_dvd_right (split_dvd hm hd sf ha hb).2.2.2)
  rw [Nat.mul_div_cancel' (show g ∣ u from hg ▸ Nat.gcd_dvd_left _ _)] at hu
  obtain ⟨v, hv⟩ := (ZMod.isUnit_iff_coprime u b).mpr hu
  rw [← hv]
  exact v.mulRight.bijective.existsUnique (1-r)

/-- Estimate (3.8) with the sign, exact gcd and digit from (2.8). -/
theorem digit_projection (u : ℕ) (hg : g = u.gcd m) (h : l ∣ m) (hm : m = g*l)
    (hd : D ∣ m) (sf : Squarefree D) (ha : a = D.gcd g) (hb : b = D/a)
    (r : ℕ) (hr : IsUnit ((r:ZMod a)-1)) (s : ZMod b)
    (hs : s * (u:ZMod b) = 1 - (r:ZMod b)) (f : (ZMod l)ˣ → ℂ) :
    (∑ x, ‖fiberProj (Nat.div_dvd_of_dvd hd) r
      (twisted h (digitUnit u hg hm) 1 f) x‖^2) ≤
      (g:ℝ) / (a.totient : ℝ)^2 *
       ∑ y, ‖fiberProj (Nat.div_dvd_of_dvd (split_dvd hm hd sf ha hb).2.2.2) s.val f y‖^2 := by
  refine unit_lift_bound h hm hd sf ha hb r 1 (by simpa using hr) _ _ ?_ f
  have hbl := (split_dvd hm hd sf ha hb).2.2.2
  have hu : (u/g : ℕ)*g = u := Nat.div_mul_cancel (hg ▸ Nat.gcd_dvd_left _ _)
  have hu' : (((u/g : ℕ):ZMod b)*(g:ZMod b)) = (u:ZMod b) := by
    rw [← Nat.cast_mul, hu]
  change (s.val : ZMod b) * ((-((u/g : ℕ) : ZMod l)).cast : ZMod b) * (g:ZMod b) = _
  rw [natCast_zmod_val, ← castHom_apply (h := hbl) (R := ZMod b), map_neg, map_natCast,
    mul_neg, neg_mul, mul_assoc, hu', hs, Nat.cast_one, neg_sub]

end Digit

section Orthogonal
variable {m k : ℕ} [NeZero m] [NeZero k]

def mode (h : k ∣ m) (r : ℕ) (F : (ZMod k)ˣ → ℂ) (x : (ZMod m)ˣ) :=
  stdAddChar (-((r:ZMod m)*x.val)) * F (unitsMap h x)

def average (h : k ∣ m) (f : (ZMod m)ˣ → ℂ) (x : (ZMod m)ˣ) :=
  (∑ t : (unitsMap h).ker, f (t.val*x)) / (Nat.card (unitsMap h).ker : ℂ)

omit [NeZero k] in
theorem average_range (h : k ∣ m) (f : (ZMod m)ˣ → ℂ) :
    ∃ F : (ZMod k)ˣ → ℂ, ∀ x, average h f x = F (unitsMap h x) := by
  choose s hs using unitsMap_surjective h
  refine ⟨fun y => average h f (s y), fun x => ?_⟩
  let t : (unitsMap h).ker := ⟨x * (s (unitsMap h x))⁻¹, MonoidHom.mem_ker.mpr
    (by rw [map_mul, map_inv, hs, mul_inv_cancel])⟩
  unfold average
  refine congrArg (· / (Nat.card (unitsMap h).ker : ℂ))
    (Fintype.sum_equiv (Equiv.mulRight t) _ _ ?_)
  intro u
  change f (u.val*x) = f (u.val * (x * (s (unitsMap h x))⁻¹) * s (unitsMap h x))
  simp [mul_assoc]

omit [NeZero k] in
theorem fiberProj_range (h : k ∣ m) (r : ℕ) (f : (ZMod m)ˣ → ℂ) :
    ∃ F, fiberProj h r f = mode h r F := by
  obtain ⟨F,hF⟩ := average_range h (fun x => stdAddChar ((r:ZMod m)*x.val) * f x)
  refine ⟨F, funext fun x => ?_⟩
  rw [mode, ← hF, average, fiberProj, ← mul_div_assoc, mul_sum]
  refine congrArg (· / (Nat.card (unitsMap h).ker : ℂ)) (sum_congr rfl fun t _ => ?_)
  rw [← mul_assoc, ← map_add_eq_mul, mul_sub, sub_eq_neg_add]

omit [NeZero k] in
/-- Pairing with an element in the projected subspace leaves the pairing
unchanged. This is the replacement used in the proof of Lemma 3.4. -/
theorem mode_pair (h : k ∣ m) (r : ℕ) (F : (ZMod k)ˣ → ℂ) (f : (ZMod m)ˣ → ℂ) :
    (∑ x, conj (mode h r F x) * fiberProj h r f x) = ∑ x, conj (mode h r F x) * f x := by
  have ht (t : (unitsMap h).ker) :
      (∑ x, conj (mode h r F x) *
        (stdAddChar ((r:ZMod m)*((t.val*x).val-x.val)) * f (t.val*x))) =
      ∑ y, conj (mode h r F y) * f y := by
    refine Fintype.sum_equiv (Equiv.mulLeft t.val) _ _ fun x => ?_
    simp only [Equiv.coe_mulLeft, mode, map_mul, ← AddChar.map_neg_eq_conj, neg_neg,
      MonoidHom.mem_ker.mp t.property, one_mul]
    rw [← mul_assoc, mul_right_comm (stdAddChar _), ← map_add_eq_mul, mul_sub, add_sub_cancel]
  have hp : (Nat.card (unitsMap h).ker : ℂ) ≠ 0 :=
    by exact_mod_cast (Nat.card_pos (α := (unitsMap h).ker)).ne'
  simp only [fiberProj, ← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]
  simp only [ht, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  exact mul_div_cancel_left₀ _ hp

omit [NeZero k] in
theorem projection_pythagoras (h : k ∣ m) (r : ℕ) (f : (ZMod m)ˣ → ℂ) :
    (∑ x, ‖f x - fiberProj h r f x‖^2) + (∑ x, ‖fiberProj h r f x‖^2) =
    ∑ x, ‖f x‖^2 := by
  have ha :
      ∑ x, (f x * conj (fiberProj h r f x)).re = ∑ x, ‖fiberProj h r f x‖^2 := by
    obtain ⟨F,he⟩ := fiberProj_range h r f
    have hv := mode_pair h r F f
    rw [← he] at hv
    have ht := congrArg Complex.re hv
    simp only [mul_comm (conj _), Complex.mul_conj, Complex.re_sum, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq] at ht
    exact ht.symm
  have he (x : (ZMod m)ˣ) :
      ‖f x - fiberProj h r f x‖^2 =
      ‖f x‖^2 + ‖fiberProj h r f x‖^2 - 2 * (f x * conj (fiberProj h r f x)).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  simp only [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, ha]
  ring

omit [NeZero k] in
theorem projection_contract (h : k ∣ m) (r : ℕ) (f : (ZMod m)ˣ → ℂ) :
    (∑ x, ‖fiberProj h r f x‖^2) ≤ ∑ x, ‖f x‖^2 :=
  (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)).trans
    (projection_pythagoras h r f).le

variable {D : ℕ} [NeZero D]

/-- Cost of all phase classes in Lemma 3.3 for a fixed conductor and
divisor, with their individual mass bounded by L. -/
theorem unit_phase_average (h : k ∣ m) (hm : m = D*k)
    {X : Type*} [Fintype X] (s : X → ZMod D) (w : X → ℝ) (L : ℝ)
    (hw : ∀ t, (∑ i with s i = t, w i) ≤ L) (f : (ZMod m)ˣ → ℂ) :
    (∑ i, w i * ∑ x, ‖fiberProj h (s i).val f x‖^2) ≤
      L * ((D:ℝ) / Nat.card (unitsMap h).ker * ∑ x, ‖f x‖^2) := by
  rw [← unit_frame h hm, ← sum_fiberwise univ s, mul_sum]
  refine sum_le_sum fun t _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hw t) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [sum_mul]
  exact sum_le_sum fun i hi => by rw [(mem_filter.mp hi).2]

end Orthogonal

section Pair
variable {m l g D : ℕ} [NeZero m] [NeZero l] [NeZero g] [NeZero D]

/-- When D is coprime to g the projected input can replace the original
input inside the pairing. This includes s = 0 and the u/v case. -/
theorem replace_input (h : l ∣ m) (hm : m = g*l) (hd : D ∣ m) (sf : Squarefree D)
    (hg : D.Coprime g) (c : (ZMod l)ˣ) (r q s : ℕ)
    (hs : (s:ZMod D) * (c.val.cast : ZMod D) * (g:ZMod D) = (r:ZMod D)-(q:ZMod D))
    (F : (ZMod (m/D))ˣ → ℂ) (f : (ZMod l)ˣ → ℂ) :
    (∑ x, conj (mode (Nat.div_dvd_of_dvd hd) r F x) * twisted h c q f x) =
      ∑ x, conj (mode (Nat.div_dvd_of_dvd hd) r F x) *
        twisted h c q (fiberProj (Nat.div_dvd_of_dvd
          (hg.dvd_of_dvd_mul_left (show D ∣ g*l from hm ▸ hd))) s f) x := by
  have hr : IsUnit ((r:ZMod 1)-(q:ZMod 1)) :=
    (Subsingleton.elim (1:ZMod 1) _ : (1:ZMod 1) = (r:ZMod 1)-(q:ZMod 1)) ▸ isUnit_one
  obtain ⟨A,_,hA,he⟩ := unit_pull h hm hd sf (show 1 = D.gcd g from hg.gcd_eq_one.symm)
    (show D = D/1 from (Nat.div_one _).symm) r q hr
  rw [← mode_pair (Nat.div_dvd_of_dvd hd) r F (twisted h c q f)]
  simp only [he c s hs f, hA rfl, mul_one]
  rfl

end Pair

end
end PierceResidues.Fourier
