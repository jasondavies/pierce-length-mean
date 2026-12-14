module

public import PierceComplex
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Conductor coordinates and Parseval for finite sums of classes

Decompose an additive frequency x modulo m by g = gcd(x,m). The reduced
frequency x/g is a unit at conductor m/g. The common factors of two
moduli then give precisely the Gram form of the sampled residue law.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset ZMod AddChar
open scoped Classical ComplexConjugate

noncomputable section

variable {m d g B a : ℕ}

abbrev Coord := Σ d : ℕ, (ZMod d)ˣ

def unitsAt (d : ℕ) : Finset (ZMod d)ˣ :=
  if h : d ≠ 0 then
    letI := NeZero.mk h
    univ
  else ∅

theorem unitsAt_all (d : ℕ) [NeZero d] : unitsAt d = univ := by
  unfold unitsAt
  rw [dite_eq_left (NeZero.ne d)]

def phase (d : ℕ) (v : ZMod d) : ℂ :=
  if h : d ≠ 0 then
    letI := NeZero.mk h
    stdAddChar v
  else 0

theorem phase_eq [NeZero d] (v : ZMod d) : phase d v = stdAddChar v := by
  unfold phase
  rw [dite_eq_left (NeZero.ne d)]

theorem phase_norm [NeZero d] (v : ZMod d) : ‖phase d v‖ = 1 := by
  rw [phase_eq, Fourier.char_norm]

theorem phase_mul [NeZero d] (v w : ZMod d) :
    phase d (v+w) = phase d v * phase d w := by
  rw [phase_eq, phase_eq, phase_eq, map_add_eq_mul]

theorem phase_conj [NeZero d] (v : ZMod d) : conj (phase d v) = phase d (-v) := by
  rw [phase_eq, phase_eq, map_neg_eq_conj]

theorem phase_scale [NeZero m] [NeZero d] (h : g*d = m) (x : ℤ) :
    phase m ((g:ZMod m) * x) = phase d x := by
  have h1 : g ≠ 0 := left_ne_zero_of_mul (h.trans_ne (NeZero.ne m))
  rw [phase_eq, phase_eq, ← Int.cast_natCast, ← Int.cast_mul, ZMod.stdAddChar_coe,
    ZMod.stdAddChar_coe, ← h, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  congr 1
  field_simp

def indexAt (s : Finset ℕ) : Finset Coord := s.sigma unitsAt
def region (B : ℕ) := indexAt (Icc 1 B)
def primitive (m : ℕ) := indexAt m.divisors

theorem mem_index {s : Finset ℕ} {i : Coord} :
    i ∈ indexAt s ↔ i.1 ∈ s ∧ i.1 ≠ 0 := by
  by_cases h : i.1 = 0
  · rw [indexAt, mem_sigma, unitsAt, dite_eq_right (not_not.mpr h)]
    simp [h]
  · let := NeZero.mk h
    simp [indexAt, unitsAt_all, h]

theorem mem_primitive {i : Coord} :
    i ∈ primitive m ↔ i.1 ∣ m ∧ m ≠ 0 := by
  rw [primitive, mem_index, Nat.mem_divisors]
  exact and_iff_left_of_imp fun h => (Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero h.2)).ne'

theorem mem_region {i : Coord} : i ∈ region B ↔ 1 ≤ i.1 ∧ i.1 ≤ B := by
  rw [region, mem_index, mem_Icc]
  omega

def expandFreq (m : ℕ) (i : Coord) : ℕ :=
  (m / i.1) * (i.2 : ZMod i.1).val

theorem expand_spec {i : Coord} (hi : i ∈ primitive m) :
    expandFreq m i < m ∧ Nat.gcd (expandFreq m i) m = m / i.1 := by
  obtain ⟨hd,hp⟩ := mem_primitive.mp hi
  have p := Nat.pos_of_ne_zero hp
  have dpos := Nat.pos_of_dvd_of_pos hd p
  have := NeZero.mk dpos.ne'
  have pg := Nat.div_pos (Nat.le_of_dvd p hd) dpos
  have mul := Nat.div_mul_cancel hd
  constructor
  · exact (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) pg).trans_eq mul
  · unfold expandFreq
    conv_lhs => rhs; rw [← mul]
    rw [Nat.gcd_mul_left, (ZMod.val_coe_unit_coprime i.2).gcd_eq_one, mul_one]

def reduceFreq (m a : ℕ) (hm : 0 < m) : Coord :=
  ⟨m / a.gcd m, ZMod.unitOfCoprime (a / a.gcd m)
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right a hm))⟩

theorem reduce_mem (hm : 0 < m) (a : ℕ) : reduceFreq m a hm ∈ primitive m :=
  mem_primitive.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _), hm.ne'⟩

theorem expand_reduce (hm : 0 < m) (ha : a < m) : expandFreq m (reduceFreq m a hm) = a := by
  have pg := Nat.gcd_pos_of_pos_right a hm
  have h : a / a.gcd m < m / a.gcd m := by
    rw [← mul_lt_mul_iff_left₀ pg, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
    exact ha
  change (m / (m / a.gcd m)) * ((a / a.gcd m : ℕ) : ZMod (m / a.gcd m)).val = _
  rw [Nat.div_div_self (Nat.gcd_dvd_right _ _) hm.ne', ZMod.val_natCast_of_lt h,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

theorem expand_inj (m : ℕ) : Set.InjOn (expandFreq m) ↑(primitive m) := by
  rintro ⟨d,x⟩ hx ⟨e,y⟩ hy h
  have h1 := (expand_spec hx).2
  rw [h, (expand_spec hy).2] at h1
  obtain ⟨hd,hp⟩ := mem_primitive.mp hx
  obtain ⟨he,_⟩ := mem_primitive.mp hy
  change d ∣ m at hd
  change e ∣ m at he
  change m/e = m/d at h1
  have de : e = d := by
    rw [← Nat.div_div_self he hp, h1, Nat.div_div_self hd hp]
  subst e
  have p := Nat.pos_of_ne_zero hp
  have pd : 0 < d := Nat.pos_of_dvd_of_pos hd p
  have := NeZero.mk pd.ne'
  have hh : x = y := Units.ext (ZMod.val_injective d
    (Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd p hd) pd) h))
  rw [hh]


theorem unit_phase_lift [NeZero m] (z : ℤ) {i : Coord} (hi : i ∈ primitive m) :
    phase i.1 ((i.2 : ZMod i.1) * z) = stdAddChar ((z : ZMod m) * (expandFreq m i : ZMod m)) := by
  obtain ⟨hd,hp⟩ := mem_primitive.mp hi
  have := NeZero.mk (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hp)).ne'
  have e := phase_scale (Nat.div_mul_cancel hd)
    (((i.2 : ZMod i.1).val : ℤ) * z)
  simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] at e
  rw [← e, phase_eq, expandFreq, Nat.cast_mul]
  congr 1
  ring

theorem additive_resolution (hm : 0 < m) (z : ℤ) :
    ∑ i ∈ primitive m, phase i.1 ((i.2 : ZMod i.1) * z) =
      if m ∣ z.natAbs then (m:ℂ) else 0 := by
  have := NeZero.mk hm.ne'
  have e := Fourier.orth (z : ZMod m)
  simp only [intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd] at e
  refine Eq.trans ?_ e
  refine sum_bij (fun i _ => (expandFreq m i : ZMod m)) (fun _ _ => mem_univ _) ?_ ?_
    (fun i hi => unit_phase_lift z hi)
  · intro i hi j hj eq
    apply expand_inj m hi hj
    simpa only [ZMod.val_natCast_of_lt (expand_spec hi).1,
      ZMod.val_natCast_of_lt (expand_spec hj).1] using congrArg ZMod.val eq
  · intro v _
    refine ⟨reduceFreq m v.val hm, reduce_mem _ _, ?_⟩
    rw [expand_reduce hm (ZMod.val_lt _), ZMod.natCast_zmod_val]


def coordinate (x : Cell) (i : Coord) : ℂ :=
  if i.1 ∣ x.modulus then phase i.1 (-(i.2 : ZMod i.1) * x.phase) else 0

theorem coordinate_pair {i : Coord} (hi : i ∈ region B) (x y : Cell) :
    conj (coordinate x i) * coordinate y i =
    if i.1 ∣ x.modulus.gcd y.modulus then phase i.1
      ((i.2 : ZMod i.1) * ((x.phase - y.phase : ℤ) : ZMod i.1)) else 0 := by
  have := NeZero.mk (Nat.ne_of_gt (mem_region.mp hi).1)
  simp only [coordinate, Nat.dvd_gcd_iff]
  split_ifs with h h' <;> try simp_all
  rw [phase_conj, ← phase_mul]
  congr 1
  ring

theorem coordinate_overlap (x y : Cell) (px : 0 < x.modulus) (hx : x.modulus ≤ B) :
    ∑ i ∈ region B, conj (coordinate x i) * coordinate y i = (overlap x y : ℂ) := by
  let m := x.modulus.gcd y.modulus
  have pm : 0 < m := Nat.gcd_pos_of_pos_left _ px
  have hm : m ≤ B := (Nat.gcd_le_left _ px).trans hx
  have e : (region B).filter (fun i => i.1 ∣ m) = primitive m := by
    ext i
    rw [mem_filter, mem_region, mem_primitive]
    refine ⟨fun h => ⟨h.2,pm.ne'⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 pm,
      (Nat.le_of_dvd pm h.1).trans hm⟩, h.1⟩⟩
  rw [sum_congr rfl (fun i h => coordinate_pair h x y), ← sum_filter, e, additive_resolution pm]
  simp only [overlap, Nat.cast_ite, Nat.cast_zero, m]

abbrev Space (B : ℕ) := EuclideanSpace ℂ ↥(region B)

def vector (B : ℕ) (f : Coord → ℂ) : Space B := WithLp.toLp 2 fun i => f i

def wave (B : ℕ) (x : Cell) : Space B := vector B (coordinate x)

theorem vector_apply (B : ℕ) (f : Coord → ℂ) (i : ↥(region B)) :
    vector B f i = f i := rfl

theorem inner_vector (B : ℕ) (f g : Coord → ℂ) :
    inner ℂ (vector B f) (vector B g) = ∑ i ∈ region B, conj (f i) * g i := by
  rw [PiLp.inner_apply, ← sum_attach (region B)]
  refine sum_congr (by ext i; simp) fun i _ => ?_
  change inner ℂ (f i) (g i) = _
  simp [RCLike.inner_apply, mul_comm]

theorem wave_inner (x y : Cell) (px : 0 < x.modulus) (hx : x.modulus ≤ B) :
    inner ℂ (wave B x) (wave B y) = (overlap x y : ℂ) :=
  (inner_vector B _ _).trans (coordinate_overlap x y px hx)

variable {ι : Type*}

def synthesis (B : ℕ) (s : Finset ι) (x : ι → Cell) (c : ι → ℂ) : Space B :=
  ∑ i ∈ s, c i • wave B (x i)

theorem synthesis_norm (s : Finset ι) (x : ι → Cell) (c : ι → ℂ)
    (hx : ∀ i ∈ s, 0 < (x i).modulus ∧ (x i).modulus ≤ B) :
    ‖synthesis B s x c‖ = residueNorm s x c := by
  have e : ‖synthesis B s x c‖^2 = gram s x c := by
    have h (v : Space B) : ‖v‖^2 = (inner ℂ v v).re := by simp [pow_two]
    rw [h, synthesis, sum_inner, Complex.re_sum, gram]
    refine sum_congr rfl fun i hi => ?_
    rw [inner_sum, Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, wave_inner _ _ (hx i hi).1 (hx i hi).2,
      ← mul_assoc]
    simp [Complex.mul_re]
  rw [residueNorm, ← e, Real.sqrt_sq (norm_nonneg _)]

end

end Paper
end PierceResidues
