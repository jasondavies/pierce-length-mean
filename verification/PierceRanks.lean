module

public import PierceHarmonic
public import PierceInitial

/-!
# Harmonic weights for competing digits and arithmetic progressions
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter

noncomputable section


variable {R A a b e : ℕ} {U : ℝ} {s : Finset ℕ}

theorem sum_injected {α β : Type*} {m : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ}
    (i : α → β) (hm : ∀ a ∈ m, i a ∈ t) (hi : Set.InjOn i m)
    (h : ∀ a ∈ m, f a ≤ g (i a)) (hp : ∀ b ∈ t, 0 ≤ g b) :
    ∑ a ∈ m, f a ≤ ∑ b ∈ t, g b := by
  classical
  refine (sum_le_sum h).trans ?_
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hm) fun b hb _ => hp b hb

def position (s : Finset ℕ) (a : ℕ) : ℕ := #(s.filter (· ≤ a))

theorem position_pos (ha : a ∈ s) : 0 < position s a :=
  card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, le_rfl⟩⟩

theorem position_strict (s : Finset ℕ) : StrictMonoOn (position s) s := by
  intro a _ b hb h
  refine card_lt_card ((ssubset_iff_of_subset ?_).mpr ⟨b, mem_filter.mpr ⟨hb, le_rfl⟩, ?_⟩)
  · exact fun _ hx => mem_filter.mpr ((mem_filter.mp hx).imp_right (·.trans h.le))
  · exact fun hx => h.not_ge (mem_filter.mp hx).2

theorem positions_bound (hR : 1 ≤ R) (hs : s ⊆ Icc 1 R) :
    ∑ a ∈ s, 1 / (position s a : ℝ) ≤ 1 + log R := by
  refine le_trans ?_ (harmonic_initial hR)
  refine sum_injected (position s) ?_ (position_strict s).injOn (fun _ _ => le_rfl)
    (fun _ _ => by positivity)
  intro a ha
  refine mem_Icc.mpr ⟨position_pos ha, (card_filter_le ..).trans ((card_le_card hs).trans ?_)⟩
  simp

/-- The term with quotient zero is the entire endpoint cost. -/
theorem progression_sum (hR : 1 ≤ R) (hA : 1 ≤ A) (hs : s ⊆ Icc A R)
    (he : 0 < e) (hm : ∀ a ∈ s, ∀ b ∈ s, a ≡ b [MOD e]) :
    ∑ a ∈ s, 1 / (a : ℝ) ≤ 1 / (A : ℝ) + (1 + log R) / e := by
  let g (k : ℕ) := if k = 0 then 1 / (A : ℝ) else 1 / (k : ℝ) / e
  have h : ∑ k ∈ Icc 0 R, g k ≤ 1 / (A : ℝ) + (1 + log R) / e := by
    rw [Icc_eq_cons_Ioc (Nat.zero_le R), sum_cons]
    have eq : Ioc 0 R = Icc 1 R := by ext; simp; omega
    rw [eq]
    simp only [g, ↓reduceIte, add_le_add_iff_left]
    refine le_trans ?_ (div_le_div_of_nonneg_right (harmonic_initial hR) (by positivity))
    simp only [div_eq_mul_inv, sum_mul]
    exact sum_le_sum fun k hk => by rw [ite_eq_right (Nat.ne_of_gt (mem_Icc.mp hk).1 : k ≠ 0)]
  refine le_trans ?_ h
  refine sum_injected (fun a => a/e)
    (fun a ha => mem_Icc.mpr ⟨Nat.zero_le _, (Nat.div_le_self ..).trans (mem_Icc.mp (hs ha)).2⟩)
    ?_ ?_ (fun k _ => by unfold g; split <;> positivity)
  · intro a ha b hb heq
    have hmod : a % e = b % e := hm a ha b hb
    change a/e = b/e at heq
    exact (Nat.mod_add_div a e).symm.trans (by rw [heq, hmod, Nat.mod_add_div])
  · intro a ha
    unfold g
    split
    · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_Icc.mp (hs ha)).1)
    · rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.div_mul_le_self a e)


def stepDigits (R A e : ℕ) (x n : ℤ) : Finset ℕ :=
  (Icc A R).filter fun a => Nat.Coprime e x.natAbs ∧ (a:ℤ)*x ≡ n [ZMOD (e : ℤ)]

theorem progression_cost (hR : 1 ≤ R) (hA : 1 ≤ A) (he : 1 ≤ e) (x n : ℤ) :
    ∑ a ∈ stepDigits R A e x n, 1 / (a : ℝ) / (max a e : ℕ) ≤
      (2 + log R) / A * (1 / (e : ℝ)) := by
  let t := stepDigits R A e x n
  have hs : t ⊆ Icc A R := filter_subset ..
  have h := progression_sum hR hA hs he (fun _ ha _ hb =>
    same_progression (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2 (mem_filter.mp hb).2.2)
  calc
    _ ≤ ∑ a ∈ t, (1 / (a:ℝ)) * (1 / (max A e : ℕ)) := by
      refine sum_le_sum fun a ha => ?_
      rw [← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast max_le_max (mem_Icc.mp (hs ha)).1 (le_refl e))
    _ ≤ (1 / (A:ℝ) + (1 + log R) / e) * (1 / (max A e : ℕ)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ 1 / (A:ℝ) * (1 / (e:ℝ)) + (1 + log R) / e * (1 / (A:ℝ)) := by
      have hl := Real.log_natCast_nonneg R
      rw [add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast le_max_right A e)) (by positivity))
        (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast le_max_left A e)) (by positivity))
    _ = _ := by ring

theorem progression_total (hR : 1 ≤ R) (hA : 1 ≤ A) (x n : ℤ) :
    ∑ e ∈ Icc 1 R, ∑ a ∈ stepDigits R A e x n, 1 / (a:ℝ) / (max a e : ℕ) ≤
      (2 * (1 + log R)^2) / A := by
  have hl := Real.log_natCast_nonneg R
  refine le_trans (sum_le_sum fun e he => progression_cost hR hA (mem_Icc.mp he).1 x n) ?_
  rw [← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (harmonic_initial hR) (by positivity)) ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)


def choices (n a : ℕ) (x : ℤ) : Finset ℕ :=
  (Icc 1 a).filter fun d => (d : ℤ) ∣ x ∧ Nat.Coprime d (denominator n a)

def rivals (n R : ℕ) (y : ℤ) : Finset ℕ :=
  (Icc 1 R).filter fun b => Nat.Coprime b n ∧ (b:ℤ) ∣ (n:ℤ) - y

theorem period_positive (ha : 0 < a) (n : ℕ) : 0 < period n a :=
  Nat.div_pos (Nat.gcd_le_right n ha) (Nat.gcd_pos_of_pos_right _ ha)

theorem true_rival {n : ℕ} (hn : 0 < n) (ha : 0 < a) (haR : a ≤ R) (x : ℤ) :
    period n a ∈ rivals (denominator n a) R (update n a x) := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨period_positive ha n, (Nat.div_le_self ..).trans haR⟩,
    (den_period hn a).symm, ?_⟩
  rw [update, sub_sub_cancel]
  exact dvd_mul_right _ _

theorem rivals_bound {n : ℕ} (ha : 0 < a) (R : ℕ) (x : ℤ) :
    (position (rivals (denominator n a) R (update n a x)) (period n a) : ℝ) ≤
      tau a * #(choices n a x) := by
  let t := period n a
  let f (b : ℕ) := (b.gcd t, b / b.gcd t)
  rw [tau, ← Nat.cast_mul, ← card_product]
  refine Nat.cast_le.mpr (card_le_card_of_injOn f ?_ ?_)
  · intro b hb
    obtain ⟨hb, hbt⟩ := mem_filter.mp hb
    obtain ⟨hr, hc, hd⟩ := mem_filter.mp hb
    have hp : 0 < b := (mem_Icc.mp hr).1
    rw [update, sub_sub_cancel] at hd
    obtain ⟨ht, hx, _⟩ := competitor hp hd
    have hg := Nat.gcd_dvd_left b t
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ht.trans (Nat.div_dvd_of_dvd
      (Nat.gcd_dvd_right _ _)), ha.ne'⟩, mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.div_pos (Nat.gcd_le_left t hp) (Nat.gcd_pos_of_pos_left _ hp),
          (Nat.div_le_self ..).trans (hbt.trans (Nat.div_le_self ..))⟩,
        hx, hc.of_dvd_left (Nat.div_dvd_of_dvd hg)⟩⟩
  · intro b _ c _ h
    have hh := congrArg (fun k : ℕ × ℕ => k.1 * k.2) h
    simpa only [f, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] using hh

end

end Paper
end PierceResidues
