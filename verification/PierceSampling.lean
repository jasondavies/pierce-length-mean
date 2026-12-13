module

public import PierceGrid
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
The transfer estimate for finite signed sums of congruence classes on an open grid.
-/

@[expose] public section

namespace PierceResidues

open Nat (gcd lcm Coprime)
open Finset

/-- The integers strictly between zero and n/C. -/
def sample (n C : ℕ) : Finset ℤ := Ioc 0 (((n : ℤ) - 1) / C)

variable {n C r : ℕ}

theorem mem_sample {x : ℤ} (hC : 0 < C) :
    x ∈ sample n C ↔ 0 < x ∧ C*x < (n : ℤ) := by
  have h : (0 : ℤ) < C := by omega
  rw [sample, mem_Ioc, Int.le_ediv_iff_mul_le h, mul_comm]
  omega

theorem progression (hn : 0 < n) (hC : 0 < C) (hr : 0 < r) (z : ℤ) :
    |((#{x ∈ sample n C | x ≡ z [ZMOD (r : ℤ)]} : ℕ) : ℝ) -
        (n : ℝ) / (C*r)| ≤ 1 := by
  let b := ((n : ℤ)-1) / C
  have hc : (0 : ℤ) < C := by omega
  have hd : (0 : ℤ) < r := by omega
  have hb : 0 ≤ b := Int.ediv_nonneg (by omega) hc.le
  have ht : b*C < (n : ℤ) := by
    have := (Int.le_ediv_iff_mul_le hc).mp (show b ≤ ((n : ℤ)-1)/C from le_rfl)
    omega
  have hb' : (n : ℤ) ≤ b*C + C := by
    have := Int.emod_lt_of_pos ((n : ℤ)-1) hc
    have he : ((n : ℤ)-1) % C + C*b = (n : ℤ)-1 := Int.emod_add_mul_ediv _ _
    rw [mul_comm] at he
    omega
  have he := Int.Ioc_filter_modEq_card 0 b hd z
  rw [Int.cast_natCast, Int.floor_div_natCast, Int.floor_div_natCast,
    ← Int.cast_sub, Int.floor_intCast, ← Int.cast_sub, Int.floor_intCast] at he
  rw [max_eq_left (sub_nonneg.mpr (Int.ediv_le_ediv hd (show 0-z ≤ b-z by omega)))] at he
  let k := #{x ∈ sample n C | x ≡ z [ZMOD (r : ℤ)]}
  change (k : ℤ) = (b-z)/r - (0-z)/r at he
  have e : (k : ℤ) * r = b - (b-z)%r + (0-z)%r := by
    rw [he, mul_comm, mul_sub]
    have e₁ := Int.emod_add_mul_ediv (b-z) r
    have e₂ := Int.emod_add_mul_ediv (0-z) r
    omega
  have hi : (k : ℤ) * r < b + r := by
    rw [e]
    have := Int.emod_nonneg (b-z) hd.ne'
    have := Int.emod_lt_of_pos (0-z) hd
    omega
  have lo : b + 1 ≤ (k : ℤ) * r + r := by
    rw [e]
    have := Int.emod_nonneg (0-z) hd.ne'
    have := Int.emod_lt_of_pos (b-z) hd
    omega
  have top : (k : ℤ) * r * C ≤ (n : ℤ) + C*r := by
    have := Int.mul_lt_mul_of_pos_right hi hc
    linarith
  have bot : (n : ℤ) ≤ (k : ℤ) * r * C + C*r := by
    have := Int.mul_le_mul_of_nonneg_right lo hc.le
    linarith
  have top' : (k : ℝ) * r * C ≤ (n : ℝ) + C*r := by exact_mod_cast top
  have bot' : (n : ℝ) ≤ (k : ℝ) * r * C + C*r := by exact_mod_cast bot
  have hcr : (0 : ℝ) < C*r := by positivity
  change |(k : ℝ) - (n : ℝ) / (C*r)| ≤ 1
  rw [abs_sub_le_iff]
  constructor <;> field_simp <;> linarith

/-- The factor n in the sampling condition x ≡ n*z (mod M) may be
cancelled from the CRT compatibility test since the moduli are free at n. -/
theorem crt_test (x y : Cell) (cx : Coprime n x.modulus) :
    ((n : ℤ) * x.phase ≡ (n : ℤ) * y.phase [ZMOD (gcd x.modulus y.modulus : ℤ)]) ↔
     gcd x.modulus y.modulus ∣ (x.phase - y.phase).natAbs := by
  have h := cx.symm.of_dvd_left (Nat.gcd_dvd_left x.modulus y.modulus)
  rw [Int.modEq_comm, Int.modEq_iff_dvd, ← mul_sub, Int.natCast_dvd, Int.natAbs_mul,
    Int.natAbs_natCast]
  exact ⟨h.dvd_of_dvd_mul_left, fun d => dvd_mul_of_dvd_right d _⟩

theorem two_classes (a b : ℕ) (s t : ℤ)
    (hc : s ≡ t [ZMOD (gcd a b : ℤ)]) :
    ∃ z : ℤ, ∀ k : ℤ, (k ≡ s [ZMOD (a : ℤ)] ∧ k ≡ t [ZMOD (b : ℤ)]) ↔
      k ≡ z [ZMOD (lcm a b : ℤ)] := by
  rw [Int.modEq_iff_dvd] at hc
  obtain ⟨u, hu⟩ := hc
  let z := s + a * Nat.gcdA a b * u
  have h₁ : s ≡ z [ZMOD (a : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨Nat.gcdA a b * u, by unfold z; ring⟩
  have h₂ : t ≡ z [ZMOD (b : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-(Nat.gcdB a b * u), ?_⟩
    rw [Nat.gcd_eq_gcd_ab] at hu
    unfold z
    linarith
  refine ⟨z, fun k => ?_⟩
  rw [← Int.lcm_natCast_natCast, ← Int.modEq_and_modEq_iff_modEq_lcm]
  exact ⟨fun h => ⟨h.1.trans h₁, h.2.trans h₂⟩,
    fun h => ⟨h.1.trans h₁.symm, h.2.trans h₂.symm⟩⟩

/-- A normalized class indicator evaluated on the integer grid. -/
def value (n : ℕ) (x : Cell) (k : ℤ) : ℝ :=
  if k ≡ n * x.phase [ZMOD (x.modulus : ℤ)] then (x.modulus : ℝ) else 0

theorem overlap_discrepancy (hn : 0 < n) (hC : 0 < C) (x y : Cell)
    (hx : 0 < x.modulus) (hy : 0 < y.modulus)
    (cx : Coprime n x.modulus) :
    |(∑ k ∈ sample n C, value n x k * value n y k) -
       (n : ℝ) / C * overlap x y| ≤ (x.modulus : ℝ) * y.modulus := by
  by_cases h : gcd x.modulus y.modulus ∣ (x.phase - y.phase).natAbs
  · obtain ⟨z, hz⟩ := two_classes _ _ _ _ ((crt_test x y cx).mpr h)
    let m := lcm x.modulus y.modulus
    have hm : 0 < m := Nat.lcm_pos hx hy
    have h₁ : (∑ k ∈ sample n C, value n x k * value n y k) =
        (#{k ∈ sample n C | k ≡ z [ZMOD (m : ℤ)]} : ℝ) * (x.modulus * (y.modulus : ℝ)) := by
      rw [← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_congr rfl (fun k _ => ?_)
      unfold m value
      simp only [← hz k]
      split_ifs <;> simp_all
    rw [h₁, overlap, ite_eq_left h]
    have h₂ : (n : ℝ)/C * gcd x.modulus y.modulus =
        (n : ℝ)/(C*m) * (x.modulus * (y.modulus : ℝ)) := by
      have hg : (gcd x.modulus y.modulus : ℝ)*m = x.modulus * (y.modulus : ℝ) :=
        by exact_mod_cast Nat.gcd_mul_lcm x.modulus y.modulus
      rw [← hg]
      field_simp
    rw [h₂, ← sub_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ x.modulus * (y.modulus : ℝ)
      by positivity)]
    exact mul_le_of_le_one_left (by positivity) (progression hn hC hm z)
  · have he : (∑ k ∈ sample n C, value n x k * value n y k) = 0 := by
      refine sum_eq_zero (fun k _ => ?_)
      unfold value
      split_ifs with h₁ h₂
      · exfalso
        apply h
        apply (crt_test x y cx).mp
        exact (h₁.symm.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))).trans
          (h₂.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)))
      all_goals simp
    rw [he, overlap, ite_eq_right h]
    simp
    positivity

/-- Second moment of a finite signed class sum on uniform residues. -/
noncomputable def energy {ι : Type*} (s : Finset ι) (f : ι → Cell) (c : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, c i * c j * overlap (f i) (f j)

/-- The discrepancy in the second moment is at most the square of the sum
of absolute coefficients times their respective moduli. The sign of each
coefficient and the number of classes are unrestricted. -/
theorem sampling {ι : Type*} (hn : 0 < n) (hC : 0 < C) (s : Finset ι)
    (f : ι → Cell) (c : ι → ℝ) (hf : ∀ i ∈ s, 0 < (f i).modulus)
    (hc : ∀ i ∈ s, Coprime n (f i).modulus) :
    |(∑ k ∈ sample n C, (∑ i ∈ s, c i * value n (f i) k)^2) -
      (n : ℝ)/C * energy s f c| ≤ (∑ i ∈ s, |c i| * (f i).modulus)^2 := by
  have he : (∑ k ∈ sample n C, (∑ i ∈ s, c i * value n (f i) k)^2) =
      ∑ i ∈ s, ∑ j ∈ s, c i * c j *
        ∑ k ∈ sample n C, value n (f i) k * value n (f j) k := by
    simp only [pow_two, sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun i _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun j _ => sum_congr rfl (fun k _ => ?_))
    ring
  rw [he, energy, pow_two, sum_mul_sum]
  simp only [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i hi => ?_))
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j hj => ?_))
  have h := overlap_discrepancy hn hC (f i) (f j) (hf i hi) (hf j hj) (hc i hi)
  rw [← mul_sum, mul_left_comm ((n : ℝ)/C) (c i * c j), ← mul_sub, abs_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ |c i| * |c j|)).trans
    (le_of_eq (by ring))

/-- Bilinear extension of the common-ending formula. This multiplies the
energy by the same factor as in Lemma 2.1, for arbitrary signed densities
admissible at two possibly different denominators. -/
theorem common_ending_bilinear {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → Cell) (g : κ → Cell) (c : ι → ℝ) (b : κ → ℝ)
    {n₁ n₂ : ℕ} (h₁ : 0 < n₁) (h₂ : 0 < n₂)
    (hf : ∀ i ∈ s, (f i).den = n₁ ∧ Coprime n₁ (f i).modulus)
    (hg : ∀ j ∈ t, (g j).den = n₂ ∧ Coprime n₂ (g j).modulus)
    (u : List ℕ) (hu : 0 < u.prod) :
    (∑ i ∈ s, ∑ j ∈ t, c i * b j * overlap ((f i).run u) ((g j).run u)) *
         (lcm (gcd n₁ u.prod) (gcd n₂ u.prod) : ℝ) =
       (∑ i ∈ s, ∑ j ∈ t, c i * b j * overlap (f i) (g j)) * (u.prod : ℝ) := by
  simp only [sum_mul]
  refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
  obtain ⟨fi, fc⟩ := hf i hi
  obtain ⟨gj, gc⟩ := hg j hj
  have he := common_ending (f i) (g j) (by rwa [fi]) (by rwa [gj])
    (by rwa [fi]) (by rwa [gj]) u hu
  rw [fi, gj] at he
  rw [mul_assoc (c i * b j), mul_assoc (c i * b j), ← Nat.cast_mul, ← Nat.cast_mul, he]

end PierceResidues
