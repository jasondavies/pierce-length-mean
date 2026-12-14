module

public import PiercePaths

/-!
# The numerical conditions used to sum the errors
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B j X : ℕ} {ξ T σ M b : ℝ}

structure OrderScale (N : ℕ) (ξ T : ℝ) : Prop extends SieveScale N ξ T where
  ready : MomentReady T
  small_cost : harmonic N ≤ poly T 0.003
  constant : 1000000 ≤ poly T 0.003

theorem order_eventually (hx : Tiny ξ) : ∀ᶠ N : ℕ in atTop, ∀ T,
    exp (0.04 * log (log N)) ≤ T → OrderScale N ξ T := by
  obtain ⟨y,hy⟩ := eventually_atTop.mp (profile_scale.and
    ((poly_constant (by norm_num : (0:ℝ) < 0.003) 1000000).and
      (tendsto_log_atTop.eventually (exp_absorb (by norm_num : (0:ℝ) < 0.003) 206))))
  filter_upwards [sieve_eventually hx,loglogN_top.eventually (eventually_ge_atTop 25),
    logN_top.eventually (eventually_ge_atTop 1),
    (scale_top (by norm_num : (0:ℝ) < 0.04)).eventually (eventually_ge_atTop y)]
      with N hs hn hl hh T ht
  have s := hs T ht
  obtain ⟨hr,hc,ha⟩ := hy T (hh.trans ht)
  refine ⟨s,hr,?_,hc⟩
  have he := log_le_log (exp_pos _) ht
  rw [log_exp] at he
  exact (harmonic_bound s.number hl).trans ((show 6+8*log (log N) ≤ 206*log T by linarith).trans ha)

namespace OrderScale

variable (s : OrderScale N ξ T)
include s

theorem largeT : 1 < T := by linarith [s.large]

theorem cost : harmonic N ≤ growth T (gamma ξ) :=
  s.small_cost.trans (((poly_le s.largeT).mpr (by norm_num : (0.003:ℝ) ≤ 4.51)).trans s.poly_cost)

theorem cst {x : ℝ} (h : x ≤ 1000000) : x ≤ poly T 0.003 := h.trans s.constant

theorem grow {x : ℝ} (h : x ≤ 10) : poly T x ≤ growth T (gamma ξ) := by
  rw [poly,growth,growth,exp_le_exp]
  linarith [s.room,mul_le_mul_of_nonneg_right h (log_nonneg s.largeT.le),log_nonneg s.largeT.le]

theorem ending_factor (hd : n ∣ N) (W : Window ξ T) (r : Div n) :
    √(∑ t ∈ (n / r.val).divisors, 1/(t:ℝ)) *
      √(2*(1+PierceResidues.harmonic W.C)) ≤ poly T 0.51 := by
  have h1 : (∑ t ∈ (n/r.val).divisors, 1/(t:ℝ)) ≤ harmonic N :=
    sum_le_sum_of_subset_of_nonneg (fun t ht => Nat.mem_divisors.mpr
      ⟨(Nat.dvd_of_mem_divisors ht).trans ((residual_dvd r).trans hd),s.number.ne'⟩)
      (fun _ _ _ => by positivity)
  have h2 : PierceResidues.harmonic W.C ≤ 1 + T := by
    rw [PierceResidues.harmonic, Fin.sum_univ_eq_sum_range (fun a : ℕ => 1/(a:ℝ))]
    refine le_trans ?_ ((harmonic_initial (W.pos.trans_le W.order)).trans (by linarith [W.top]))
    rw [← sum_filter_of_ne (p := fun a => 0 < a) (by
      intro a _ hn
      by_contra h
      simp [Nat.eq_zero_of_not_pos h] at hn)]
    exact sum_le_sum_of_subset_of_nonneg (fun _ ha => mem_Icc.mpr
      ⟨(mem_filter.mp ha).2, (mem_range.mp (mem_filter.mp ha).1).le⟩) (fun _ _ _ => by positivity)
  have hp : 0 ≤ PierceResidues.harmonic W.C := sum_nonneg fun _ _ => by positivity
  refine le_of_sq_le_sq ?_ (poly_pos ..).le
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),sq,poly_mul]
  refine (mul_le_mul (h1.trans s.small_cost)
    (show 2*(1+PierceResidues.harmonic W.C) ≤ 6*T by linarith [s.largeT])
    (by positivity) (poly_pos ..).le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (s.cst (by norm_num : (6:ℝ) ≤ 1000000)) s.time.le) (poly_pos ..).le).trans ?_
  have he : T = poly T 1 := by simpa using (poly_nat s.time 1).symm
  nth_rw 3 [he]
  rw [poly_mul,poly_mul]
  exact (poly_le s.largeT).mpr (by norm_num)

theorem absorb_error : 256 * poly T 0.51 * growth T (-0.00000001) ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (s.cheap_const (by norm_num))
    (s.grow (by norm_num)) (poly_pos ..).le (growth_pos ..).le) (growth_pos ..).le).trans ?_
  rw [growth_mul,growth_mul,← growth_zero T]
  exact (growth_le s.time).mpr (by linarith [s.sizes.1,s.sizes.2,s.small])

end OrderScale


end

end Paper
end PierceResidues
