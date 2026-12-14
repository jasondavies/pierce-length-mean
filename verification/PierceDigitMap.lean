module

public import PierceCoordinates

/-!
# The digit operator on conductor blocks

The common cutoff B is an integer. Values beyond it are read as zero.
Every output block reads just one input block for each digit.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset ZMod AddChar
open scoped Classical ComplexConjugate

noncomputable section

variable {n m d g B a : ℕ}

abbrev Row (d : ℕ) := (ZMod d)ˣ → ℂ

def entry (f : Space B) (i : Coord) : ℂ :=
  if h : i ∈ region B then f ⟨i,h⟩ else 0

def row (f : Space B) (d : ℕ) : Row d := fun x => entry f ⟨d,x⟩

theorem entry_vector (f : Coord → ℂ) {i : Coord} (h : i ∈ region B) :
    entry (vector B f) i = f i := by rw [entry, dite_eq_left h, vector_apply]

theorem row_vector (f : Coord → ℂ) (hd : 0 < d) (hb : d ≤ B) (x : (ZMod d)ˣ) :
    row (vector B f) d x = f ⟨d,x⟩ :=
  entry_vector _ (mem_region.mpr ⟨hd,hb⟩)

theorem row_wave (c : Cell) (hd : 0 < d) (hb : d ≤ B) (x : (ZMod d)ˣ) :
    row (wave B c) d x = coordinate c ⟨d,x⟩ := row_vector _ hd hb x

def point (B : ℕ) (i : Coord) : Space B →ₗ[ℂ] ℂ where
  toFun f := entry f i
  map_add' f g := by
    unfold entry
    split <;> simp [PiLp.add_apply]
  map_smul' c f := by
    unfold entry
    split <;> simp [PiLp.smul_apply]

theorem row_sum {ι : Type*} (s : Finset ι) (f : ι → Space B) (d : ℕ) (x : (ZMod d)ˣ) :
    row (∑ i ∈ s, f i) d x = ∑ i ∈ s, row (f i) d x :=
  map_sum (point B ⟨d,x⟩) _ _

theorem row_smul (c : ℂ) (f : Space B) (d : ℕ) (x : (ZMod d)ˣ) :
    row (c • f) d x = c * row f d x := map_smul (point B ⟨d,x⟩) c f

theorem row_add (f g : Space B) (d : ℕ) (x : (ZMod d)ˣ) :
    row (f+g) d x = row f d x + row g d x := map_add (point B ⟨d,x⟩) _ _

theorem row_zero (B d : ℕ) (x : (ZMod d)ˣ) : row (0 : Space B) d x = 0 :=
  map_zero (point B ⟨d,x⟩)

theorem row_sub (f g : Space B) (d : ℕ) (x : (ZMod d)ˣ) :
    row (f-g) d x = row f d x - row g d x := map_sub (point B ⟨d,x⟩) _ _

theorem space_ext {f g : Space B}
    (h : ∀ d, 0 < d → d ≤ B → ∀ x, row f d x = row g d x) : f = g := by
  apply PiLp.ext
  rintro ⟨⟨d,x⟩,hi⟩
  have e := h d (mem_region.mp hi).1 (mem_region.mp hi).2 x
  simpa only [row, entry, dite_eq_left hi] using e

def source (a d : ℕ) := d / a.gcd d

theorem source_dvd (a d : ℕ) : source a d ∣ d :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

theorem source_pos (a : ℕ) (hd : 0 < d) : 0 < source a d :=
  Nat.pos_of_dvd_of_pos (source_dvd a d) hd

theorem source_le (a d : ℕ) : source a d ≤ d := Nat.div_le_self _ _

theorem source_mul (a d : ℕ) : a.gcd d * source a d = d :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

theorem red_unit (a : ℕ) (hd : 0 < d) : (a / a.gcd d).Coprime (source a d) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hd)

def preunit (a : ℕ) (hd : 0 < d) (x : (ZMod d)ˣ) : (ZMod (source a d))ˣ :=
  -(unitOfCoprime _ (red_unit a hd)) * unitsMap (source_dvd a d) x

theorem unit_reduction [NeZero d] (h : m ∣ d) (x : (ZMod d)ˣ) :
    (unitsMap h x : ZMod m) = ((x : ZMod d).val : ZMod m) := by
  rw [unitsMap_val, ← ZMod.castHom_apply (h := h), ZMod.natCast_val, ZMod.castHom_apply]

theorem preunit_val (a : ℕ) (hd : 0 < d) (x : (ZMod d)ˣ) :
    (preunit a hd x : ZMod (source a d)) =
      -((a / a.gcd d : ℕ) : ZMod (source a d)) * ((x : ZMod d).val : ZMod (source a d)) := by
  have := NeZero.mk hd.ne'
  rw [preunit, Units.val_mul, Units.val_neg, coe_unitOfCoprime, unit_reduction]

theorem phase_preunit (a : ℕ) (hd : 0 < d) (x : (ZMod d)ˣ) (z : ℤ) :
    phase d (-(x : ZMod d)) * phase (source a d)
      (-(preunit a hd x : ZMod (source a d)) * z) =
    phase d (-(x : ZMod d) * ((1 - (a:ℤ)*z : ℤ) : ZMod d)) := by
  have := NeZero.mk hd.ne'
  have := NeZero.mk (source_pos a hd).ne'
  have h := phase_scale (source_mul a d) (((a / a.gcd d : ℕ) : ℤ) * (x : ZMod d).val * z)
  simp only [Int.cast_mul, Int.cast_natCast] at h
  rw [preunit_val, neg_mul, neg_mul, neg_mul, neg_neg, ← h, ← phase_mul, ZMod.natCast_zmod_val, Int.cast_sub,
    Int.cast_one, Int.cast_mul, Int.cast_natCast]
  congr 1
  have e : (a.gcd d : ZMod d) * ((a / a.gcd d : ℕ) : ZMod d) = (a:ZMod d) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  linear_combination (↑x : ZMod d) * z * e


def permitted (n a d : ℕ) : Prop :=
  a.gcd d = (period n a).gcd d ∧ (source a d).Coprime n ∧ d.Coprime (denominator n a)

def multiplier (n a d : ℕ) : ℂ := if permitted n a d then 1 else 0

theorem multiplier_le (n a d : ℕ) : ‖multiplier n a d‖ ≤ 1 := by
  unfold multiplier
  split <;> simp

def transport (B a : ℕ) (k : ℕ → ℂ) : Space B →ₗ[ℂ] Space B where
  toFun f := vector B fun i => if h : 0 < i.1 then
    k i.1 * (phase i.1 (-(i.2 : ZMod i.1)) * row f (source a i.1) (preunit a h i.2)) else 0
  map_add' f g := by
    apply PiLp.ext
    intro i
    simp only [vector_apply, PiLp.add_apply, dite_eq_left (show 0 < i.val.1 from (mem_region.mp i.2).1), row_add, mul_add]
  map_smul' z f := by
    apply PiLp.ext
    intro i
    simp only [RingHom.id_apply, vector_apply, PiLp.smul_apply, dite_eq_left (show 0 < i.val.1 from (mem_region.mp i.2).1),
      row_smul, smul_eq_mul]
    ring

def push (B n a : ℕ) := transport B a (multiplier n a)

theorem row_transport (a : ℕ) (k : ℕ → ℂ) (f : Space B) (hd : 0 < d)
    (hb : d ≤ B) (x : (ZMod d)ˣ) :
    row (transport B a k f) d x =
      k d * (phase d (-(x:ZMod d)) * row f (source a d) (preunit a hd x)) := by
  unfold transport
  simp only [LinearMap.coe_mk, AddHom.coe_mk, row_vector _ hd hb, dite_eq_left hd]

theorem push_wave (c : Cell) (h : 0 < c.den) (hc : c.den.Coprime c.modulus)
    (a B : ℕ) :
    push B c.den a (wave B c) = wave B (c.step a) := by
  apply space_ext
  intro d hd hb x
  have e : d ∣ (c.step a).modulus ↔ permitted c.den a d ∧ source a d ∣ c.modulus := by
    simp only [Cell.step, conductor_test h hc a d hd, permitted, source, and_assoc]
  rw [push, row_transport _ _ _ hd hb, row_wave _ hd hb,
    row_wave _ (source_pos a hd) ((source_le a d).trans hb)]
  simp only [coordinate, multiplier]
  by_cases g : permitted c.den a d
  · rw [ite_eq_left g, one_mul]
    by_cases u : source a d ∣ c.modulus
    · rw [ite_eq_left u, ite_eq_left (e.mpr ⟨g,u⟩)]
      exact phase_preunit a hd x c.phase
    · rw [ite_eq_right u, ite_eq_right (fun hd => u (e.mp hd).2), mul_zero]
  · rw [ite_eq_right g, zero_mul, ite_eq_right (fun h' => g (e.mp h').1)]

end

end Paper
end PierceResidues
