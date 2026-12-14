module

public import PierceLargePrimes

/-!
# Discarding large squares and choosing the projection divisor
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {X A p n a d k b : ℕ} {T ξ c : ℝ}

def noSquare (T : ℝ) (a : ℕ) := ∀ l : ℕ, l^2 ∣ a → log l ≤ 0.0005*T

def regular (ξ T : ℝ) (a : ℕ) := eligible ξ T a ∧ noSquare T a

theorem regular_dvd (ha : 0 < a) (h : regular ξ T a) (hd : d ∣ a) :
    regular ξ T d :=
  ⟨eligible_dvd ha h.1 hd, fun l hl => h.2 l (hl.trans hd)⟩

/-- There is no need to construct the radical. Remove a square, then
remove all remaining primes shared with b. -/
theorem squarefree_choice (ha : 0 < a) (h : regular ξ T a) (hb : 0 < b) :
    ∃ D : ℕ, D ∣ a ∧ Squarefree D ∧ eligible ξ T D ∧ D.Coprime b ∧
      log a - 0.001*T - log b ≤ log D := by
  obtain ⟨m,d,he,hs⟩ := exists_sq_mul_squarefree a
  have h1 : 0 < m^2*d := he.symm ▸ ha
  have hm := Nat.pos_of_mul_pos_right h1
  have hp : 0 < m := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hm
  have hd := Nat.pos_of_mul_pos_left h1
  have h2 : m^2 ∣ a := ⟨d,he.symm⟩
  have h3 : d ∣ a := dvd_of_mul_left_dvd (show m^2*d ∣ a by rw [he])
  let g := d.gcd b
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ hb
  have hgd : g ∣ d := Nat.gcd_dvd_left ..
  have h4 := Nat.div_dvd_of_dvd hgd
  have h5 := Nat.div_pos (Nat.le_of_dvd hd hgd) gp
  refine ⟨d/g,h4.trans h3,hs.squarefree_of_dvd h4,eligible_dvd ha h.1 (h4.trans h3),
    Nat.coprime_div_gcd_of_squarefree hs hb.ne', ?_⟩
  have h6 : log a = 2 * log m + (log g + log (↑(d/g):ℝ)) := by
    rw [← log_mul (by positivity) (by positivity), ← Nat.cast_mul, Nat.mul_div_cancel' hgd,
      ← he, Nat.cast_mul, log_mul (by positivity) (by positivity), Nat.cast_pow, log_pow]
    norm_num
  have h7 := log_le_log (by positivity : (0:ℝ) < g)
    (show (g:ℝ) ≤ b by exact_mod_cast Nat.gcd_le_right d hb)
  linarith [h.2 m h2]

theorem inverse_square_tail (ha : 1 ≤ A) (X : ℕ) :
    ∑ l ∈ Icc A X, 1 / (l:ℝ)^2 ≤ 2 / (A:ℝ) := by
  by_cases h : A ≤ X
  · let f (i : ℕ) := -(2 / (i:ℝ))
    calc
      _ ≤ ∑ l ∈ Ico A (X+1), (f (l+1) - f l) := by
        rw [show Icc A X = Ico A (X+1) by ext; simp]
        refine sum_le_sum fun i hi => ?_
        have hp : (1:ℝ) ≤ i := by exact_mod_cast ha.trans (mem_Ico.mp hi).1
        unfold f
        push_cast
        field_simp
        linarith
      _ ≤ _ := by
        rw [sum_Ico_sub _ (by omega)]
        unfold f
        linarith [show 0 ≤ 2 / (↑(X+1):ℝ) by positivity]
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge h)]
    positivity

theorem harmonic_multiples (hk : 0 < k) (hX : 1 ≤ X) :
    ∑ a ∈ Icc 1 X with k ∣ a, 1 / (a:ℝ) ≤ (1 / (k:ℝ)) * (1 + log X) := by
  have h := tilt_multiples (N := 1) Nat.one_pos hk (t := 0) (z := 0) le_rfl le_rfl X
  simpa only [gcdWeight, zero_mul, exp_zero] using
    h.trans (mul_le_mul_of_nonneg_left (tilt_zero 1 hX) (by positivity))

theorem square_cost (T : ℝ) (hX : 1 ≤ X) :
    ∑ a ∈ Icc 1 X with ¬noSquare T a, 1 / (a:ℝ) ≤
      2 / exp (0.0005*T) * (1 + log X) := by
  let H := ⌈exp (0.0005*T)⌉₊
  have h1 : exp (0.0005*T) ≤ H := Nat.le_ceil _
  have h2 : 0 < H := by exact_mod_cast (exp_pos _).trans_le h1
  let s := (Icc 1 X).filter fun a => ¬noSquare T a
  have choose : ∀ a ∈ s, ∃ l ∈ Icc H X, l^2 ∣ a := by
    intro a ha
    obtain ⟨ha,ht⟩ := mem_filter.mp ha
    unfold noSquare at ht
    push Not at ht
    obtain ⟨l,hl,he⟩ := ht
    obtain ⟨hp,hq⟩ := mem_Icc.mp ha
    have hd : l ∣ a := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hl
    have hm := Nat.pos_of_dvd_of_pos hd hp
    exact ⟨l,mem_Icc.mpr ⟨Nat.ceil_le.mpr ((le_log_iff_exp_le (by positivity)).mp he.le),
      (Nat.le_of_dvd hp hd).trans hq⟩,hl⟩
  choose! r hr hd using choose
  have hp := log_natCast_nonneg X
  rw [← sum_fiberwise_of_maps_to hr]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((inverse_square_tail h2 X).trans
    (div_le_div_of_nonneg_left (by norm_num) (exp_pos _) h1)) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun l hl => ?_
  have h3 : 0 < l := h2.trans_le (mem_Icc.mp hl).1
  have h4 := harmonic_multiples (show 0 < l^2 by positivity) hX
  rw [Nat.cast_pow] at h4
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) h4
  intro a ha
  obtain ⟨ha', rfl⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨(mem_filter.mp ha').1,hd a ha'⟩


theorem sum_exclude {ι : Type*} (s : Finset ι) (p q r : ι → Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (h : ∀ a ∈ s, r a → p a ∨ q a) (f : ι → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) :
    ∑ a ∈ s with r a, f a ≤ (∑ a ∈ s with p a, f a) + ∑ a ∈ s with q a, f a := by
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  have := h a ha
  have := hf a ha
  split_ifs <;> grind

theorem regular_cost (hξ : 0 < ξ) (hξ' : ξ ≤ 0.01) : ∀ᶠ T : ℝ in atTop,
    ∀ X : ℕ, 1 ≤ X → log X ≤ T →
    ∑ a ∈ Icc 1 X with ¬regular ξ T a, 1 / (a:ℝ) ≤ exp (-0.02*ξ*T) := by
  filter_upwards [large_prime_cost hξ, exp_absorb (show 0 < 0.005*ξ by positivity) 5,
    eventually_ge_atTop 1] with T h h5 ht X hx hl
  refine le_trans (sum_exclude _ (fun a => ¬eligible ξ T a) (fun a => ¬noSquare T a)
    _ (fun a _ => by unfold regular; tauto) _ (fun _ _ => by positivity)) ?_
  refine le_trans (add_le_add (h X hx hl) (square_cost T hx)) ?_
  rw [show -0.02 * ξ * T = 0.005*ξ*T + -0.025*ξ*T by ring, exp_add]
  have h1 := exp_le_exp.mpr (show -(0.0005*T) ≤ -0.025*ξ*T by nlinarith)
  have h2 : 0 ≤ 1 + log X := by linarith [log_natCast_nonneg X]
  rw [div_eq_mul_inv, ← exp_neg]
  nlinarith [mul_le_mul h1 (by linarith : 1 + log X ≤ 2*T) h2 (exp_pos _).le,
    mul_le_mul_of_nonneg_right h5 (exp_pos (-0.025*ξ*T)).le,
    mul_le_mul_of_nonneg_right ht (exp_pos (-0.025*ξ*T)).le]

end

end Paper
end PierceResidues
