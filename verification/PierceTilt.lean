module

public import PierceHarmonic

/-!
# Harmonic sums tilted by the gcd

The von Mangoldt identity bounds the increase of the weighted sum on
each subinterval of exponents. This gives both the small variable power
and the fixed power in the denominator estimates of Section 6.1.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter

noncomputable section

variable {N X d a : ℕ} {s t z K : ℝ}

def gcdWeight (N : ℕ) (t : ℝ) (a : ℕ) : ℝ := exp (t * log (Nat.gcd N a : ℝ)) / a

def tilt (N X : ℕ) (t : ℝ) : ℝ := ∑ a ∈ Icc 1 X, gcdWeight N t a

def gcdRate (N : ℕ) (z : ℝ) : ℝ :=
  ∑ d ∈ N.divisors, mangoldt d * (exp (z * log d) / d)

theorem tilt_nonneg (N X : ℕ) (t : ℝ) : 0 ≤ tilt N X t :=
  sum_nonneg fun _ _ => div_nonneg (exp_pos _).le (by positivity)

theorem tilt_zero (N : ℕ) (hx : 1 ≤ X) : tilt N X 0 ≤ 1 + log X := by
  simpa only [tilt, gcdWeight, zero_mul, exp_zero] using harmonic_initial hx

theorem gcdWeight_multiple (hn : 0 < N) (hd : 0 < d) (ha : 0 < a)
    (ht : 0 ≤ t) (hz : t ≤ z) :
    gcdWeight N t (d*a) ≤ exp (z * log d) / d * gcdWeight N t a := by
  have pg := Nat.gcd_pos_of_pos_left a hn
  have h : Nat.gcd N (d*a) ≤ d * Nat.gcd N a :=
    (Nat.le_of_dvd (by have := Nat.gcd_pos_of_pos_left d hn; positivity)
      (Nat.gcd_mul_right_dvd_mul_gcd N d a)).trans
        (Nat.mul_le_mul_right _ (Nat.gcd_le_right N hd))
  have b := Real.log_le_log (show (0 : ℝ) < Nat.gcd N (d*a) by
    exact_mod_cast Nat.gcd_pos_of_pos_left _ hn) (show (Nat.gcd N (d*a) : ℝ) ≤ d * (Nat.gcd N a : ℝ)
      by exact_mod_cast h)
  rw [log_mul (by positivity) (by positivity)] at b
  unfold gcdWeight
  rw [Nat.cast_mul, div_mul_div_comm, ← Real.exp_add]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left b ht).trans (by
      rw [mul_add]
      exact add_le_add_left (mul_le_mul_of_nonneg_right hz (log_natCast_nonneg d)) _))) (by positivity)

theorem tilt_multiples (hn : 0 < N) (hd : 0 < d) (ht : 0 ≤ t) (hz : t ≤ z) (X : ℕ) :
    ∑ a ∈ Icc 1 X with d ∣ a, gcdWeight N t a ≤ exp (z * log d) / d * tilt N X t := by
  rw [tilt, mul_sum]
  refine sum_le_sum_of_injOn (fun a => a / d) ?_ ?_ ?_ ?_
  · intro a ha b hb h
    exact (Nat.mul_div_cancel' (mem_filter.mp ha).2).symm.trans
      ((congrArg (d * ·) h).trans (Nat.mul_div_cancel' (mem_filter.mp hb).2))
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    obtain ⟨h, hg⟩ := mem_filter.mp ha
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hg) hd, (Nat.div_le_self _ _).trans h2⟩
  · intro a ha
    obtain ⟨h, hg⟩ := mem_filter.mp ha
    have p := Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp h).1 hg) hd
    simpa only [Nat.mul_div_cancel' hg] using gcdWeight_multiple hn hd p ht hz
  · intros
    unfold gcdWeight
    positivity

theorem tilt_log (hn : 0 < N) (ht : 0 ≤ t) (hz : t ≤ z) (X : ℕ) :
    ∑ a ∈ Icc 1 X, log (Nat.gcd N a : ℝ) * gcdWeight N t a ≤ gcdRate N z * tilt N X t := by
  have eq (a : ℕ) : log (Nat.gcd N a : ℝ) =
      ∑ d ∈ N.divisors, if d ∣ a then mangoldt d else 0 := by
    rw [← mangoldt_sum, ← sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff, Ne,
      (Nat.gcd_pos_of_pos_left a hn).ne', hn.ne', not_false_eq_true, and_true]
  simp_rw [eq, sum_mul]
  rw [sum_comm, gcdRate, sum_mul]
  refine sum_le_sum fun d hd => ?_
  simp only [ite_mul, zero_mul, ← sum_filter, ← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (tilt_multiples hn (Nat.pos_of_mem_divisors hd) ht hz X)
    (mangoldt_nonneg _)


theorem tilt_step (hn : 0 < N) (hst : s ≤ t) (ht : 0 ≤ t) (hz : t ≤ z)
    (hk : gcdRate N z ≤ K) (hs : (t-s) * K ≤ 1/2) (X : ℕ) :
    tilt N X t ≤ 2 * tilt N X s := by
  have hd : 0 ≤ t-s := sub_nonneg.mpr hst
  have h : tilt N X t - tilt N X s ≤ (t-s) *
      ∑ a ∈ Icc 1 X, log (Nat.gcd N a : ℝ) * gcdWeight N t a := by
    rw [tilt, tilt, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun a _ => ?_
    let y := log (Nat.gcd N a : ℝ)
    have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((s-t)*y))
      (exp_pos (t*y)).le
    rw [← exp_add, show (s-t)*y + t*y = s*y by ring] at e
    unfold gcdWeight
    rw [← sub_div, ← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    change exp (t*y) - exp (s*y) ≤ (t-s) * (y * exp (t*y))
    linarith
  have b := (tilt_log hn ht hz X).trans (mul_le_mul_of_nonneg_right hk (tilt_nonneg N X t))
  have a := h.trans (mul_le_mul_of_nonneg_left b hd)
  rw [← mul_assoc] at a
  linarith [a.trans (mul_le_mul_of_nonneg_right hs (tilt_nonneg N X t))]

theorem tilt_general (hn : 0 < N) (hx : 1 ≤ X) (hz : 0 ≤ z)
    (hk : gcdRate N z ≤ K) (hp : 0 ≤ K) :
    tilt N X z ≤ (1 + log X) * exp (2 + 2*z*K) := by
  let k := ⌈2*z*K⌉₊ + 1
  have pk : 0 < (k:ℝ) := by unfold k; positivity
  have lower : 2*z*K ≤ (k:ℝ) := (Nat.le_ceil _).trans (by unfold k; simp)
  have upper : (k:ℝ) ≤ 2 + 2*z*K := by
    unfold k
    rw [Nat.cast_add_one]
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*z*K)]
  have aux (i : ℕ) (hi : i ≤ k) :
      tilt N X (i * (z / (k:ℝ))) ≤ (1 + log X) * exp i := by
    induction i with
    | zero => simpa using tilt_zero N hx
    | succ i ih =>
      have hz' : (↑(i+1:ℕ)) * (z / (k:ℝ)) ≤ z := by
        rw [← mul_div_assoc, div_le_iff₀ pk, mul_comm z]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hz
      have b : ((↑(i+1:ℕ)) * (z / (k:ℝ)) - i * (z / (k:ℝ))) * K ≤ 1/2 := by
        rw [Nat.cast_add_one, add_mul, one_mul, add_sub_cancel_left, div_mul_eq_mul_div,
          div_le_iff₀ pk]
        linarith
      refine (tilt_step hn ?_ (by positivity) hz' hk b X).trans ?_
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) (by positivity)
      · have he := mul_le_mul_of_nonneg_right
          (show (2:ℝ) ≤ exp 1 by linarith [Real.add_one_le_exp 1])
          (tilt_nonneg N X (i * (z / (k:ℝ))))
        refine he.trans ((mul_le_mul_of_nonneg_left (ih (by omega)) (exp_pos _).le).trans ?_)
        rw [Nat.cast_add_one, exp_add]
        exact le_of_eq (by ring)
  have e := aux k le_rfl
  rw [mul_div_cancel₀ _ pk.ne'] at e
  exact e.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr upper) (by
    linarith [log_natCast_nonneg X]))


theorem rate_bound (h : 1 ≤ log N) (hz : 0 ≤ z) (hc : z ≤ 1/3) :
    gcdRate N z ≤ exp (z * (3/2 * log (log N))) * (2 * log (log N) + 1) + 1 := by
  have hp : 0 < log N := by linarith
  let S := log (log N)
  have hs : 0 ≤ S := Real.log_nonneg h
  have b : ∑ d ∈ N.divisors, mangoldt d / log N = 1 := by
    simp only [div_eq_mul_inv, ← sum_mul, mangoldt_sum, mul_inv_cancel₀ hp.ne']
  have c := mul_le_mul_of_nonneg_left (mangoldt_divisors h)
    (exp_pos (z * (3/2 * S))).le
  refine le_trans ?_ (add_le_add c b.le)
  rw [gcdRate, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have pd := Nat.pos_of_mem_divisors hd
  have md := mangoldt_nonneg d
  by_cases small : log (d:ℝ) ≤ 3/2 * S
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← mul_div_assoc, ← mul_div_assoc, mul_comm (mangoldt d)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left small hz)) md) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have he : exp (z * log (d:ℝ)) / d ≤ 1 / log N := by
      rw [← exp_log (by positivity : (0:ℝ) < d)]
      rw [log_exp, ← exp_sub, one_div, ← exp_log hp, ← exp_neg, exp_le_exp]
      change _ ≤ -S
      nlinarith [mul_le_mul_of_nonneg_right hc (log_natCast_nonneg d)]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left he md

theorem rate_small (h : 1 ≤ log N) (hs : 7 ≤ log (log N)) :
    gcdRate N (1 / (6 * log (log N))) ≤ 3 * log (log N) := by
  let S := log (log N)
  have hp : 0 < S := by unfold S; linarith
  change gcdRate N (1 / (6 * S)) ≤ 3 * S
  have hz : 1 / (6*S) ≤ 1/3 := by
    rw [div_le_iff₀ (by positivity)]
    unfold S
    linarith
  refine (rate_bound h (by positivity) hz).trans ?_
  change exp (1 / (6 * S) * (3/2 * S)) * (2*S+1) + 1 ≤ _
  rw [show 1 / (6 * S) * (3/2 * S) = 1/4 by field_simp; ring]
  have he : exp (1/4) ≤ 4/3 := (exp_bound_div_one_sub_of_interval
    (by norm_num) (by norm_num)).trans (by norm_num)
  have b := mul_le_mul_of_nonneg_right he (show 0 ≤ 2*S+1 by positivity)
  change 7 ≤ S at hs
  linarith

theorem tilt_small (hn : 0 < N) (h : 1 ≤ log N) (hs : 7 ≤ log (log N)) (hx : 1 ≤ X) :
    tilt N X (1/(6*log (log N))) ≤ 2 * (1+log X) := by
  have hp : 0 < log (log N) := by linarith
  refine le_trans (tilt_step hn (by positivity) (by positivity) le_rfl (rate_small h hs) ?_ X)
    (mul_le_mul_of_nonneg_left (tilt_zero N hx) (by norm_num))
  rw [sub_zero]
  field_simp
  norm_num

end

end Paper
end PierceResidues
