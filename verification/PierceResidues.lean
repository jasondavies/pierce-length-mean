module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Ring

/-!
Arithmetic of the common ending in the uniform mean paper.
All quotient and gcd arguments below work for arbitrary lists of positive digits.
The analytic estimates and the mean bound are outside the scope of this file.
-/

@[expose] public section

namespace PierceResidues

open Nat (gcd lcm Coprime)

variable {n P M M₁ M₂ t₁ t₂ : ℕ}

/-- Removing the common factor of the first digit suffices before the next gcd. -/
theorem split_gcd (hn : 0 < n) (P Q : ℕ) :
    gcd n (P * Q) = gcd n P * gcd (n / gcd n P) Q := by
  have h : 0 < gcd n P := Nat.gcd_pos_of_pos_left _ hn
  have cp := Nat.coprime_div_gcd_div_gcd h
  calc
    _ = gcd (gcd n P * (n / gcd n P)) (gcd n P * (P / gcd n P) * Q) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    _ = _ := by rw [mul_assoc, Nat.gcd_mul_left, cp.symm.gcd_mul_left_cancel_right]

def denominator (n P : ℕ) := n / gcd n P

def period (n P : ℕ) := P / gcd n P

theorem den_pos (hn : 0 < n) (P : ℕ) : 0 < denominator n P :=
  Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hn)

theorem den_mul (hn : 0 < n) (P Q : ℕ) :
    denominator n (P * Q) = denominator (denominator n P) Q := by
  unfold denominator
  rw [split_gcd hn P Q, Nat.div_div_eq_div_mul]

theorem period_mul (hn : 0 < n) (P Q : ℕ) :
    period n (P * Q) = period n P * period (denominator n P) Q := by
  unfold period denominator
  rw [split_gcd hn P Q, Nat.div_mul_div_comm (Nat.gcd_dvd_right _ _)
    (Nat.gcd_dvd_right _ _)]

theorem den_period (hn : 0 < n) (P : ℕ) :
    Coprime (denominator n P) (period n P) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hn)

/-- The normalized residue coordinate, with the density supported on one class. -/
structure Cell where
  den : ℕ
  modulus : ℕ
  phase : ℤ

def Cell.step (c : Cell) (a : ℕ) : Cell where
  den := denominator c.den a
  modulus := c.modulus * period c.den a
  phase := 1 - (a : ℤ) * c.phase

def Cell.run (c : Cell) (u : List ℕ) : Cell := u.foldl Cell.step c

theorem run_formula (c : Cell) (hn : 0 < c.den) (u : List ℕ) :
    (c.run u).den = denominator c.den u.prod ∧
    (c.run u).modulus = c.modulus * period c.den u.prod := by
  induction u generalizing c with
  | nil => simp [Cell.run, denominator, period]
  | cons a u ih =>
    have h := ih (c.step a) (den_pos hn a)
    simpa only [Cell.run, List.foldl_cons, List.prod_cons, den_mul hn, period_mul hn,
      Cell.step, mul_assoc] using h

theorem run_admissible (c : Cell) (hn : 0 < c.den)
    (h : Coprime c.den c.modulus) (u : List ℕ) :
    Coprime (c.run u).den (c.run u).modulus := by
  obtain ⟨h1, h2⟩ := run_formula c hn u
  rw [h1, h2]
  exact (h.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))).mul_right
    (den_period hn _)

theorem phase_difference (x y : Cell) (u : List ℕ) :
    ((x.run u).phase - (y.run u).phase).natAbs = u.prod * (x.phase - y.phase).natAbs := by
  induction u generalizing x y with
  | nil => simp [Cell.run]
  | cons a u ih =>
    change (((x.step a).run u).phase - ((y.step a).run u).phase).natAbs = _
    have h : (x.step a).phase - (y.step a).phase = -((a : ℤ) * (x.phase - y.phase)) := by
      simp only [Cell.step]
      ring
    rw [ih, h, Int.natAbs_neg, Int.natAbs_mul, List.prod_cons]
    simp only [Int.natAbs_natCast]
    ring

private theorem clear (h₁ : 0 < t₁) (d₁ : t₁ ∣ P) (t₂ M : ℕ) :
    (M * (P / t₁)) * lcm t₁ t₂ = (M * (t₂ / gcd t₁ t₂)) * P := by
  have h : t₁ * (t₂ / gcd t₁ t₂) = lcm t₁ t₂ := by
    apply Nat.mul_left_cancel (Nat.gcd_pos_of_pos_left t₂ h₁)
    rw [Nat.gcd_mul_lcm, mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  rw [← h]
  calc
    _ = M * (t₂ / gcd t₁ t₂) * (P / t₁ * t₁) := by ring
    _ = _ := by rw [Nat.div_mul_cancel d₁]

/-- The gcd of the new moduli, with the lcm cleared. -/
theorem periods_gcd (h₁ : 0 < t₁) (h₂ : 0 < t₂) (d₁ : t₁ ∣ P) (d₂ : t₂ ∣ P)
    (c₁ : Coprime t₁ M₁) (c₂ : Coprime t₂ M₂) :
    gcd (M₁ * (P / t₁)) (M₂ * (P / t₂)) * lcm t₁ t₂ = gcd M₁ M₂ * P := by
  have h := clear h₂ d₂ t₁ M₂
  rw [Nat.lcm_comm, Nat.gcd_comm] at h
  rw [← Nat.gcd_mul_right, clear h₁ d₁ t₂ M₁, h, Nat.gcd_mul_right]
  have hcop := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left t₂ h₁)
  have c₁' := c₁.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left t₁ t₂))
  have c₂' := c₂.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right t₁ t₂))
  rw [(c₂'.mul_right hcop.symm).gcd_mul_right_cancel, c₁'.gcd_mul_right_cancel_right]

/-- The arithmetic value of the inner product of two normalized class indicators. -/
def overlap (x y : Cell) : ℕ :=
  if gcd x.modulus y.modulus ∣ (x.phase - y.phase).natAbs then gcd x.modulus y.modulus else 0

theorem compatible_iff (x y : Cell) (hx : 0 < x.den) (hy : 0 < y.den)
    (cx : Coprime x.den x.modulus) (cy : Coprime y.den y.modulus)
    (u : List ℕ) (hu : 0 < u.prod) :
    gcd (x.run u).modulus (y.run u).modulus ∣ ((x.run u).phase - (y.run u).phase).natAbs ↔
      gcd x.modulus y.modulus ∣ (x.phase - y.phase).natAbs := by
  let t := gcd x.den u.prod
  let s := gcd y.den u.prod
  have ht : 0 < t := Nat.gcd_pos_of_pos_left _ hx
  have hs : 0 < s := Nat.gcd_pos_of_pos_left _ hy
  have ct : Coprime t x.modulus := cx.of_dvd_left (Nat.gcd_dvd_left _ _)
  have cs : Coprime s y.modulus := cy.of_dvd_left (Nat.gcd_dvd_left _ _)
  have h := periods_gcd ht hs (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _) ct cs
  have cop : Coprime (gcd x.modulus y.modulus) (lcm t s) :=
    ((ct.symm.of_dvd_left (Nat.gcd_dvd_left _ _)).mul_right
      (cs.symm.of_dvd_left (Nat.gcd_dvd_right _ _))).of_dvd_right (Nat.lcm_dvd_mul _ _)
  rw [(run_formula x hx u).2, (run_formula y hy u).2, phase_difference]
  change gcd (x.modulus * (u.prod / t)) (y.modulus * (u.prod / s)) ∣
      u.prod * (x.phase - y.phase).natAbs ↔ _
  rw [← Nat.mul_dvd_mul_iff_right (Nat.lcm_pos ht hs), h, mul_assoc, mul_comm _ u.prod,
    Nat.mul_dvd_mul_iff_left hu]
  exact ⟨cop.dvd_of_dvd_mul_right, fun d => dvd_mul_of_dvd_left d _⟩

/-- The common-ending formula in Lemma 2.1, in integral form, for arbitrary classes. -/
theorem common_ending (x y : Cell) (hx : 0 < x.den) (hy : 0 < y.den)
    (cx : Coprime x.den x.modulus) (cy : Coprime y.den y.modulus)
    (u : List ℕ) (hu : 0 < u.prod) :
    overlap (x.run u) (y.run u) * lcm (gcd x.den u.prod) (gcd y.den u.prod)
      = overlap x y * u.prod := by
  unfold overlap
  simp only [compatible_iff x y hx hy cx cy u hu]
  split
  · rw [(run_formula x hx u).2, (run_formula y hy u).2]
    exact periods_gcd (Nat.gcd_pos_of_pos_left _ hx) (Nat.gcd_pos_of_pos_left _ hy)
      (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      (cx.of_dvd_left (Nat.gcd_dvd_left _ _)) (cy.of_dvd_left (Nat.gcd_dvd_left _ _))
  · simp


/-- The exact divisor test for the conductor of a pushed class. -/
theorem conductor_test (hn : 0 < n) (hM : Coprime n M) (a d : ℕ) (hd : 0 < d) :
    d ∣ M * period n a ↔
      gcd a d = gcd (period n a) d ∧ Coprime (d / gcd a d) n ∧
      Coprime d (denominator n a) ∧ d / gcd a d ∣ M := by
  let h := gcd n a
  let b := period n a
  have hh : h ∣ n := Nat.gcd_dvd_left _ _
  have hab : a = h * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n a)).symm
  have hden : denominator n a ∣ n := Nat.div_dvd_of_dvd hh
  have hbd := Nat.gcd_pos_of_pos_right b hd
  have eq : d ∣ M * b ↔ d / gcd b d ∣ M := by
    have dvd := Nat.gcd_dvd_right b d
    constructor
    · intro hdb
      have cp := (Nat.coprime_div_gcd_div_gcd hbd).symm
      apply cp.dvd_of_dvd_mul_right
      rw [Nat.div_dvd_iff_dvd_mul dvd hbd, mul_left_comm,
        Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      exact hdb
    · intro hm
      rw [Nat.div_dvd_iff_dvd_mul dvd hbd] at hm
      exact hm.trans (by rw [mul_comm]; exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left b d))
  constructor
  · intro hs
    have hdiv := eq.mp hs
    have cp := hM.symm.of_dvd_left hdiv
    have cp' := (cp.of_dvd_right hh).symm
    have e : gcd a d = gcd b d := by
      let k := gcd b d
      have e₁ : gcd a d = gcd (k * (h * (b/k))) (k * (d/k)) := by
        rw [mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left b d),
          Nat.mul_div_cancel' (Nat.gcd_dvd_right b d), hab]
      rw [e₁, Nat.gcd_mul_left, cp'.gcd_mul_left_cancel,
          (Nat.coprime_div_gcd_div_gcd hbd).gcd_eq_one, mul_one]
    refine ⟨e, e.symm ▸ cp, ?_, e.symm ▸ hdiv⟩
    exact ((hM.symm.of_dvd_right hden).mul_left (den_period hn a).symm).of_dvd_left hs
  · rintro ⟨e, _, _, hk⟩
    exact eq.mpr (e ▸ hk)

end PierceResidues
