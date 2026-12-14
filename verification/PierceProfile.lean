module

public import PierceMajorPrimes

/-!
# A degree-nine bound for the squared envelope
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n d B i k : ℕ} {T E b : ℝ} {f : Space B}

def profileRemainder :=
  (40 + profileTail) * ∑' n : ℕ, 1/(n:ℝ)^(1+1/2:ℝ)

theorem premium_sum (hn : 1 ≤ n) :
    ∑ p ∈ smallPrimes n, premium p ≤
      9 * log (12 + 32 * log n) + profileRemainder := by
  simp only [premium,sum_add_distrib]
  have hs := prime_harmonic hn (S := smallPrimes n) (fun _ h => mem_smallPrimes.mp h)
  have ht := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 1+1/2)).sum_le_tsum
    (smallPrimes n) (fun i _ => by positivity)
  have hp : 0 ≤ 40 + profileTail := by linarith [profileTail_nonneg]
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 9))
    (mul_le_mul_of_nonneg_left ht hp))
  simp only [mul_sum, mul_one_div]

theorem profile_moment (hn : 1 ≤ n) :
    ∑ d ∈ Icc 1 n, profile 2 d ^ 2 / (d:ℝ) ≤
      (12 + 32 * log n)^9 * exp profileRemainder := by
  refine le_trans (le_of_eq (sum_congr rfl fun d hd =>
    profile_factor (show 0 < d from (mem_Icc.mp hd).1))) ?_
  have h := initial_euler n profileTerm (fun _ _ _ => by unfold profileTerm; positivity)
    (fun _ _ => profileTerm_zero _) premium (fun _ hp => premium_bound (mem_smallPrimes.mp hp).1)
  refine h.trans ((exp_le_exp.mpr (premium_sum hn)).trans (le_of_eq ?_))
  have := log_natCast_nonneg n
  rw [exp_add,← Nat.cast_ofNat (n := 9),exp_nat_mul,exp_log (by positivity)]

theorem profile_total (ht : 1 ≤ T) :
    ∑ d ∈ Icc 1 ⌊exp (4*T)⌋₊, profile 2 d ^ 2 / (d:ℝ) ≤
      T^9 * (140^9 * exp profileRemainder) := by
  have hx : 1 ≤ ⌊exp (4*T)⌋₊ := Nat.le_floor (by simpa using one_le_exp (show 0 ≤ 4*T by positivity))
  have he : log (⌊exp (4*T)⌋₊:ℝ) ≤ 4*T :=
    (log_le_iff_le_exp (Nat.cast_pos.mpr hx)).mpr (Nat.floor_le (exp_pos _).le)
  rw [← mul_assoc,← mul_pow]
  refine (profile_moment hx).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ?_ (by linarith) _) (exp_pos ..).le)
  linarith [log_natCast_nonneg (⌊exp (4*T)⌋₊)]

def poly (T c : ℝ) := growth (log T) c

theorem poly_pos (T c : ℝ) : 0 < poly T c := growth_pos ..

theorem poly_mul (T a b : ℝ) : poly T a * poly T b = poly T (a+b) := growth_mul ..

theorem poly_le (ht : 1 < T) {a b : ℝ} : poly T a ≤ poly T b ↔ a ≤ b :=
  growth_le (log_pos ht)

theorem poly_one (ht : 1 ≤ T) (hc : 0 ≤ b) : 1 ≤ poly T b := growth_one (log_nonneg ht) hc

theorem poly_nat (ht : 0 < T) (k : ℕ) : poly T k = T^k := by
  rw [poly,growth,exp_nat_mul,exp_log ht]

theorem poly_constant (hc : 0 < b) (c : ℝ) : ∀ᶠ T : ℝ in atTop, c ≤ poly T b := by
  filter_upwards [tendsto_log_atTop.eventually (slow_constant hc (log (max c 1)))] with T h
  exact (le_max_left c 1).trans ((log_le_iff_le_exp (by positivity)).mp h)

theorem profile_scale : ∀ᶠ T : ℝ in atTop,
    ∑ d ∈ Icc 1 ⌊exp (4*T)⌋₊, profile 2 d ^ 2 / (d:ℝ) ≤ poly T 4.51 ^ 2 := by
  filter_upwards [eventually_ge_atTop 1,poly_constant (by norm_num : (0:ℝ) < 0.02)
    (140^9 * exp profileRemainder)] with T ht hh
  refine (profile_total ht).trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans
    (le_of_eq ?_))
  rw [← poly_nat (by positivity) 9,poly_mul,sq,poly_mul]
  norm_num

theorem envelope.row_bound {w : ℕ → ℝ} (hf : envelope w f E) (hd : 0 < d) :
    powerRow (row f d) ≤ w d ^ 2 / d * E^2 := by
  have := NeZero.mk hd.ne'
  refine le_trans (sum_le_sum (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hf d hd x) 2)) ?_
  rw [sum_const,nsmul_eq_mul,unitsAt_all,card_univ, ZMod.card_units_eq_totient]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le d))
    (sq_nonneg _)).trans (le_of_eq ?_)
  field_simp

def MomentReady (T : ℝ) :=
  ∑ d ∈ Icc 1 ⌊exp (4*T)⌋₊, profile 2 d ^ 2 / (d:ℝ) ≤ poly T 4.51 ^ 2

theorem envelope.norm (hr : MomentReady T) (he : 0 ≤ E) (hf : envelope (profile i) f E)
    (hs : bounded (4*T) f) (hi : i ≤ 2) :
    ‖f‖ ≤ poly T 4.51 * E := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (poly_pos ..).le he)
  rw [← power_total,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (sq_nonneg E))
  rw [sum_mul, ← sum_filter_of_ne (p := fun d => row f d ≠ 0) (by
    intro d _ h
    exact fun he => h (by rw [he,powerRow_zero]))]
  refine sum_injected id ?_ Function.injective_id.injOn ?_ (fun _ _ => by positivity)
  · intro d hd
    obtain ⟨hd,ne⟩ := mem_filter.mp hd
    have hp := (mem_Icc.mp hd).1
    exact mem_Icc.mpr ⟨hp,Nat.le_floor ((log_le_iff_le_exp (Nat.cast_pos.mpr hp)).mp (hs _ ne))⟩
  · intro d hd
    refine (hf.row_bound (mem_Icc.mp (mem_filter.mp hd).1).1).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (profile_nonneg ..) (profile_mono hi _) _) (Nat.cast_nonneg _)) (sq_nonneg _)

end

end Paper
end PierceResidues
