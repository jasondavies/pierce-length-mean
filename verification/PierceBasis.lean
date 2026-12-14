module

public import PierceDigitMap

/-!
# Finite Fourier inversion on the admissible subspace

Each coordinate of conductor m is an average over the m translates of
a class of modulus m. This keeps the bound on the modulus in every
occurrence of the common-ending identity.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset ZMod AddChar
open scoped Classical ComplexConjugate

noncomputable section

variable {n m B Q a : ℕ} {f g : Space B}

def Supports (n Q : ℕ) (f : Space B) : Prop :=
  ∀ i : Coord, entry f i ≠ 0 → i.1 ≤ Q ∧ i.1.Coprime n

theorem supports_zero (n Q B : ℕ) : Supports n Q (0 : Space B) := by
  intro i h
  exact False.elim (h (map_zero (point B i)))

theorem Supports.mono (h : Supports n Q f) {R : ℕ} (b : Q ≤ R) : Supports n R f :=
  fun i hi => ⟨(h i hi).1.trans b, (h i hi).2⟩

theorem Supports.smul (h : Supports n Q f) (z : ℂ) : Supports n Q (z • f) := by
  intro i hi
  apply h
  intro e
  exact hi ((map_smul (point B i) z f).trans (by change z * entry f i = 0; rw [e, mul_zero]))

theorem Supports.add (h : Supports n Q f) (k : Supports n Q g) : Supports n Q (f+g) := by
  intro i hi
  by_cases t : entry f i = 0
  · apply k
    intro e
    exact hi ((map_add (point B i) f g).trans (by change entry f i + entry g i = 0; rw [t,e,add_zero]))
  exact h i t

theorem Supports.sub (h : Supports n Q f) (k : Supports n Q g) : Supports n Q (f-g) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (-1))

theorem supports_sum {ι : Type*} (s : Finset ι) (F : ι → Space B)
    (h : ∀ i ∈ s, Supports n Q (F i)) : Supports n Q (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact supports_zero _ _ _
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem wave_support (c : Cell) (B : ℕ) (p : 0 < c.modulus) (cp : c.den.Coprime c.modulus) :
    Supports c.den c.modulus (wave B c) := by
  intro i hi
  have h : i.1 ∣ c.modulus := by
    by_contra hn
    apply hi
    unfold entry
    split
    · simp [wave, vector_apply, coordinate, hn]
    · rfl
  exact ⟨Nat.le_of_dvd p h, cp.symm.of_dvd_left h⟩

theorem entry_mem {i : Coord} (h : entry f i ≠ 0) : i ∈ region B := by
  by_contra p
  apply h
  simp [entry, p]

theorem Supports.push (h : Supports n Q f) (pa : 0 < a) :
    Supports (denominator n a) (Q*a) (Paper.push B n a f) := by
  rintro ⟨d,x⟩ hi
  obtain ⟨hd,hb⟩ := mem_region.mp (entry_mem hi)
  change 0 < d at hd
  change row (Paper.push B n a f) d x ≠ 0 at hi
  rw [Paper.push, row_transport _ _ _ hd hb] at hi
  have h' : permitted n a d := by
    by_contra hh
    simp [multiplier, hh] at hi
  have h'' : row f (source a d) (preunit a hd x) ≠ 0 :=
    right_ne_zero_of_mul (right_ne_zero_of_mul hi)
  have b : source a d ≤ Q := (h _ h'').1
  refine ⟨?_, h'.2.2⟩
  change d ≤ Q*a
  exact (source_mul a d).symm.le.trans (by
    rw [mul_comm]
    exact Nat.mul_le_mul b (Nat.gcd_le_left _ pa))

def spike (B : ℕ) (i : Coord) : Space B := vector B fun j => if i = j then 1 else 0

theorem spike_coord (i : Coord) (hd : 0 < m) (hb : m ≤ B) (x : (ZMod m)ˣ) :
    row (spike B i) m x = if i = ⟨m,x⟩ then 1 else 0 := row_vector _ hd hb x

theorem spike_decomp (f : Space B) :
    ∑ i ∈ region B, entry f i • spike B i = f := by
  apply space_ext
  intro m h b x
  rw [row_sum]
  simp only [row_smul, spike_coord _ h b, mul_ite, mul_one, mul_zero, sum_ite_eq',
    ite_eq_left (show (⟨m,x⟩ : Coord) ∈ region B from mem_region.mpr ⟨h,b⟩)]
  rfl

theorem expand_phase [NeZero m] {i : Coord} (hi : i ∈ primitive m) (z : ZMod m) :
    phase i.1 (-(i.2 : ZMod i.1) * (z.val : ZMod i.1)) =
    stdAddChar (-(z * (expandFreq m i : ZMod m))) := by
  have e := unit_phase_lift (-(z.val:ℤ)) hi
  simpa only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, mul_neg, neg_mul] using e


def translateCell (n m : ℕ) (z : ZMod m) : Cell := ⟨n,m,z.val⟩

def scalar [NeZero m] (i : Coord) (z : ZMod m) : ℂ :=
  stdAddChar (z * (expandFreq m i : ZMod m)) / (m:ℂ)

theorem diagonal_sum [NeZero m] {i j : Coord} (hi : i ∈ primitive m) (hj : j ∈ primitive m) :
    ∑ z : ZMod m, scalar i z * phase j.1 (-(j.2 : ZMod j.1) * (z.val : ZMod j.1)) =
      if i = j then 1 else 0 := by
  have e (z : ZMod m) :
      scalar i z * phase j.1 (-(j.2 : ZMod j.1) * (z.val : ZMod j.1)) =
        stdAddChar (((expandFreq m i : ZMod m) - (expandFreq m j : ZMod m)) * z) / m := by
    rw [scalar, expand_phase hj, div_mul_eq_mul_div, ← map_add_eq_mul]
    congr 2
    ring
  have h : ((expandFreq m i : ZMod m) - (expandFreq m j : ZMod m) = 0) ↔ i = j := by
    rw [sub_eq_zero]
    refine ⟨fun t => expand_inj m hi hj ?_, by rintro rfl; rfl⟩
    simpa only [val_natCast_of_lt (expand_spec hi).1, val_natCast_of_lt (expand_spec hj).1]
      using congrArg ZMod.val t
  simp only [e, ← sum_div, Fourier.orth, h]
  split <;> simp [NeZero.ne m]

theorem spike_formula [NeZero m] (n B : ℕ) {i : Coord} (hi : i ∈ primitive m) :
    ∑ z : ZMod m, scalar i z • wave B (translateCell n m z) = spike B i := by
  apply space_ext
  intro d hd hb x
  rw [row_sum, spike_coord _ hd hb]
  simp only [row_smul, row_wave _ hd hb, coordinate, translateCell, Int.cast_natCast]
  by_cases h : d ∣ m
  · simp only [ite_eq_left h]
    exact diagonal_sum (j := ⟨d,x⟩) hi (mem_primitive.mpr ⟨h, NeZero.ne _⟩)
  · have hi' : i ≠ ⟨d,x⟩ := by rintro rfl; exact h (mem_primitive.mp hi).1
    simp [h, hi']

theorem wave_induction {p : Space B → Prop} (h : Supports n Q f) (h0 : p 0)
    (ha : ∀ v w, p v → p w → p (v+w)) (hs : ∀ c : ℂ, ∀ v, p v → p (c • v))
    (hw : ∀ x : Cell, x.den = n → 0 < x.modulus → x.modulus ≤ Q → x.den.Coprime x.modulus →
      p (wave B x)) : p f := by
  have sum' {α : Type} (s : Finset α) (v : α → Space B) (hv : ∀ i ∈ s, p (v i)) :
      p (∑ i ∈ s, v i) := by
    classical
    induction s using Finset.induction_on with
    | empty => rwa [sum_empty]
    | @insert i s hi ih =>
      rw [sum_insert hi]
      exact ha _ _ (hv i (mem_insert_self _ _)) (ih fun j hj => hv j (mem_insert_of_mem hj))
  rw [← spike_decomp f]
  refine sum' _ _ fun i hi => ?_
  by_cases he : entry f i = 0
  · rwa [he,zero_smul]
  obtain ⟨b,k⟩ := h i he
  have hp : 0 < i.1 := (mem_region.mp hi).1
  have := NeZero.mk hp.ne'
  have hh : i ∈ primitive i.1 := mem_primitive.mpr ⟨dvd_refl _,hp.ne'⟩
  refine hs _ _ ?_
  rw [← spike_formula n _ hh]
  exact sum' _ _ fun z _ => hs _ _ (hw (translateCell n i.1 z) rfl hp b k.symm)

end

end Paper
end PierceResidues
