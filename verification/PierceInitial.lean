module

public import PierceGrid

/-!
Integer congruences for the initial word estimate in Lemma 5.1.
The arguments are valid on arbitrary integer lifts of the residue coordinates.
-/

@[expose] public section

namespace PierceResidues

open Nat (Coprime gcd)

variable {n a b d g e t : ℕ} {x : ℤ}

/-- One physical numerator step, defined even for unrestricted integer inputs. -/
def update (n a : ℕ) (x : ℤ) : ℤ := denominator n a - (period n a : ℤ)*x

theorem update_scaled (n a : ℕ) (x : ℤ) :
    (gcd n a : ℤ) * update n a x = n - (a : ℤ)*x := by
  rw [update, mul_sub, ← mul_assoc, ← Int.natCast_mul, ← Int.natCast_mul,
    period, denominator, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

/-- For each competitor b sharing the output, the quotient of b by its
gcd with the true multiplier t divides the input. The pair recovers b. -/
theorem competitor (hb : 0 < b) (hd : (b : ℤ) ∣ (t : ℤ)*x) :
    let c := gcd b t
    c ∣ t ∧ (↑(b/c) : ℤ) ∣ x ∧ c*(b/c) = b := by
  have hp := Nat.gcd_pos_of_pos_left t hb
  have hl := Nat.gcd_dvd_left b t
  have hr := Nat.gcd_dvd_right b t
  refine ⟨hr, Int.natCast_dvd.mpr ?_, Nat.mul_div_cancel' hl⟩
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at hd
  apply (Nat.coprime_div_gcd_div_gcd hp).dvd_of_dvd_mul_left
  rw [← Nat.mul_dvd_mul_iff_left hp, ← mul_assoc, Nat.mul_div_cancel' hl,
    Nat.mul_div_cancel' hr]
  exact hd

/-- A divisor of the new denominator divides the updated numerator if and
only if it divides the input, even when the input has common factors. -/
theorem trace_back (hn : 0 < n) (h : d ∣ denominator n a) :
    (d : ℤ) ∣ update n a x ↔ (d : ℤ) ∣ x := by
  have hc := (den_period hn a).of_dvd_left h
  have hd := Int.natCast_dvd_natCast.mpr h
  rw [update]
  constructor
  · intro ht
    have he := dvd_sub hd ht
    rw [sub_sub_cancel, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at he
    exact Int.natCast_dvd.mpr (hc.dvd_of_dvd_mul_left he)
  · intro hx
    exact dvd_sub hd (dvd_mul_of_dvd_right hx _)

/-- The necessary congruence concerns the original digit a. Its coefficient
is a unit modulo e even if g and e are not coprime. -/
theorem initial_progression (hd : 0 < d) (ht : (d : ℤ) ∣ update n a x) :
    let g := gcd d x.natAbs
    let e := d/g
    g ∣ denominator n a ∧ (g : ℤ) ∣ x ∧
    Coprime e (x / g).natAbs ∧
      (a : ℤ) * (x/g) ≡ (n : ℤ)/g [ZMOD (e : ℤ)] := by
  let g := gcd d x.natAbs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hg' : (g : ℤ) ≠ 0 := by omega
  have hgd : g ∣ d := Nat.gcd_dvd_left _ _
  have hx : (g : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hu : (g : ℤ) ∣ update n a x := (Int.natCast_dvd_natCast.mpr hgd).trans ht
  have hdn : g ∣ denominator n a := by
    have hh := dvd_add hu (dvd_mul_of_dvd_right hx (period n a : ℤ))
    rw [update, sub_add_cancel] at hh
    exact Int.natCast_dvd_natCast.mp hh
  have hn : (g : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr
    (hdn.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))
  change g ∣ _ ∧ _ ∧ Coprime (d / g) (x / (g : ℤ)).natAbs ∧
    (a : ℤ) * (x/g) ≡ (n : ℤ)/g [ZMOD (↑(d/g) : ℤ)]
  refine ⟨hdn, hx, ?_, ?_⟩
  · rw [Int.natAbs_ediv_of_dvd hx, Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd hg
  · rw [Int.modEq_iff_dvd, ← mul_dvd_mul_iff_left hg', ← Int.natCast_mul,
      Nat.mul_div_cancel' hgd, mul_sub, Int.mul_ediv_cancel' hn, mul_left_comm,
      Int.mul_ediv_cancel' hx, ← update_scaled]
    exact dvd_mul_of_dvd_right ht _

theorem same_progression {n' y : ℤ} (cop : Coprime e y.natAbs)
    (ha : (a : ℤ)*y ≡ n' [ZMOD (e : ℤ)]) (hb : (b : ℤ)*y ≡ n' [ZMOD (e : ℤ)]) :
    a ≡ b [MOD e] := by
  have h := ha.trans hb.symm
  rw [Int.modEq_iff_dvd, ← sub_mul, Int.natCast_dvd, Int.natAbs_mul] at h
  rw [Nat.modEq_iff_dvd, Int.natCast_dvd]
  exact cop.dvd_of_dvd_mul_right h

/-- One list of valid auxiliary divisors.
The accumulator n is the current denominator. For each step d divides
the numerator before the update and is coprime to the next denominator.
The first gcd on a tail involves the numerator *before* the previous step. -/
def Witnesses (n : ℕ) (x : ℤ) (prev : Option ℤ) :
    List (ℕ × ℕ) → List ℕ → Prop
  | [], [] => True
  | (a,d) :: u, g :: gs =>
      0 < d ∧ (d : ℤ) ∣ x ∧ Coprime d (denominator n a) ∧
      g = (match prev with | none => d | some y => gcd d y.natAbs) ∧
      Witnesses (denominator n a) (update n a x) (some x) u gs
  | _, _ => False

theorem tail_divides {u : List (ℕ × ℕ)} {gs : List ℕ} (hn : 0 < n)
    (hw : Witnesses (denominator n a) (update n a x) (some x) u gs) :
    gs.prod ∣ denominator n a ∧ (gs.prod : ℤ) ∣ x ∧ gs.Pairwise Coprime := by
  induction u generalizing n a x gs with
  | nil =>
    cases gs with
    | nil => simp
    | cons => simp [Witnesses] at hw
  | cons pair u ih =>
    obtain ⟨a', d⟩ := pair
    cases gs with
    | nil => simp [Witnesses] at hw
    | cons g gs =>
      simp only [Witnesses] at hw
      obtain ⟨hd, ht, hc, rfl, wt⟩ := hw
      obtain ⟨hs, hx, hgs⟩ := ih (den_pos hn a) wt
      have hds : gs.prod ∣ denominator n a :=
        hs.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
      have hp := (initial_progression hd ht)
      have cp := (hc.of_dvd_left (Nat.gcd_dvd_left d x.natAbs)).of_dvd_right hs
      rw [List.prod_cons]
      refine ⟨cp.mul_dvd_of_dvd_of_dvd hp.1 hds, ?_, List.pairwise_cons.mpr ⟨?_, hgs⟩⟩
      · rw [Int.natCast_dvd]
        exact cp.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right _ _) (Int.natCast_dvd.mp
          ((trace_back hn hds).mp hx))
      · exact fun b hb => cp.of_dvd_right (List.dvd_prod hb)

/-- The product test on the initial coordinate and pairwise coprimality. -/
theorem initial_divides {u : List (ℕ × ℕ)} {gs : List ℕ} (hn : 0 < n)
    (hw : Witnesses n x none u gs) :
    (gs.prod : ℤ) ∣ x ∧ gs.Pairwise Coprime := by
  cases u with
  | nil =>
    cases gs with
    | nil => simp
    | cons => simp [Witnesses] at hw
  | cons pair u =>
    obtain ⟨a, d⟩ := pair
    cases gs with
    | nil => simp [Witnesses] at hw
    | cons g gs =>
      simp only [Witnesses] at hw
      obtain ⟨_, hd, hc, rfl, hw⟩ := hw
      obtain ⟨hs, hx, hgs⟩ := tail_divides hn hw
      have cp := hc.of_dvd_right hs
      rw [List.prod_cons, Int.natCast_dvd]
      exact ⟨cp.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hd) (Int.natCast_dvd.mp hx),
        List.pairwise_cons.mpr ⟨fun b hb => cp.of_dvd_right (List.dvd_prod hb), hgs⟩⟩

end PierceResidues
