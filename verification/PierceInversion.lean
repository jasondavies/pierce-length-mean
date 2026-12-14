module

public import PierceHarmonic
public import PierceMean

/-!
# From subgrid estimates to Theorem 1.2

The factor N in the record stays fixed while the grid denominator runs
through N/b. For log b > L/100 we use the trivial bound. For all other b
the allowed error is τ(b²) times the target rate.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter

noncomputable section

variable {N X D : ℕ} {c C x L S ε : ℝ}

def subgridAt (N D X : ℕ) (ε : ℝ) : Prop :=
  (∀ b ∈ N.divisors, log b ≤ log N / 100 →
    recordLawAt (N/b) X (record N D) (tau (b^2) * ε)) ∧
  terminated N X (full N) ≤ ε

def liftCost (N : ℕ) (ε : ℝ) : ℝ :=
  harmonic N ^ 6 * ε + 2 * tau N ^ 2 * exp (-(log N) / 100)

theorem lift_ge (hN : 0 < N) (he : 0 ≤ ε) : ε ≤ liftCost N ε :=
  le_trans (le_mul_of_one_le_left he (one_le_pow₀ (harmonic_one_le hN)))
    (le_add_of_nonneg_right (by positivity))

theorem lift_joint (hN : 0 < N) (hX : 1 ≤ X) (he : 0 ≤ ε) (h : subgridAt N D X ε) :
    jointLawAt N X (record N D) (liftCost N ε) := by
  let E (b : ℕ) := if log b ≤ log N / 100 then tau (b^2) * ε else 2
  have bnd : ∀ b ∈ N.divisors, recordLawAt (N/b) X (record N D) (E b) := by
    intro b hb
    unfold E
    split
    next h1 => exact h.1 b hb h1
    next => exact recordLawAt.trivial hX _ _
  intro f hf
  refine (joint_invert hN E bnd f hf).trans ?_
  let tail := 2 * tau N * exp (-(log N) / 100)
  have hsum :
      (∑ b ∈ N.divisors, tau b / b * E b) ≤
      ∑ b ∈ N.divisors, (tau b / b * tau (b^2) * ε + tail) := by
    refine sum_le_sum fun b hb => ?_
    have hp := Nat.pos_of_mem_divisors hb
    have ht := tau_nonneg N
    have ht' := tau_nonneg b
    have ht'' := tau_nonneg (b^2)
    unfold E tail
    split
    next => rw [← mul_assoc]; exact le_add_of_nonneg_right (by positivity)
    next h1 =>
      have h2 : 1 / (b:ℝ) ≤ exp (-(log N) / 100) := by
        rw [← Real.log_le_iff_le_exp (by positivity), one_div, Real.log_inv]
        linarith
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [show tau b / b * 2 = 2 * tau b * (1 / b) by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (tau_mono hN (Nat.dvd_of_mem_divisors hb)) (by norm_num)) h2 (by positivity) (by positivity)
  refine hsum.trans ?_
  rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, liftCost]
  exact add_le_add (mul_le_mul_of_nonneg_right (subgrid_cost N) he)
    (by unfold tail tau; exact le_of_eq (by ring))

theorem subgrid_transfer (hN : 0 < N) (hX : 1 ≤ X) (he : 0 ≤ ε) (h : subgridAt N D X ε) :
    comparisonAt N D X (2 * harmonic N * liftCost N ε) :=
  comparison_of_joint hN (lift_joint hN hX he h) (h.2.trans (lift_ge hN he))
    (by linarith [harmonic_one_le hN]) (reduced_cost hN)

theorem comparisonAt.mono {δ : ℝ} (h : comparisonAt N D X ε) (he : ε ≤ δ) :
    comparisonAt N D X δ := by
  refine ⟨fun s hs => ⟨fun f hf => ?_, ?_⟩, fun f hf => (h.2 f hf).trans he⟩
  · exact ((h.1 s hs).1 f hf).trans he
  · exact ((h.1 s hs).2).trans he

/-- Polynomial costs in S are absorbed uniformly through x ≤ L/(96 S). -/
theorem power_absorb (hc : 0 < c) (k : ℕ) :
    ∀ᶠ S : ℝ in atTop, 1 ≤ S ∧
      (14 * S) ^ k ≤ exp (c / 2 * (96 * S)) := by
  have htop := tendsto_id.atTop_mul_const (by norm_num : (0:ℝ) < 14)
  have ht : Tendsto (fun s : ℝ => 14*s) atTop atTop := by
    simpa only [id, mul_comm] using htop
  have hl := Real.isLittleO_log_id_atTop.def (by positivity : 0 < c / ((k:ℝ) + 1))
  filter_upwards [eventually_ge_atTop 1, ht.eventually hl] with S hs h
  refine ⟨hs, (Real.log_le_iff_le_exp (by positivity)).mp ?_⟩
  rw [Real.log_pow]
  simp only [Real.norm_eq_abs, id, abs_of_pos (by linarith : 0 < 14*S),
    abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ 14*S))] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
  nlinarith [Real.log_nonneg (by linarith : 1 ≤ 14*S)]

theorem lift_decay (hL : 0 ≤ L) (hx : 1/2 ≤ x) (hr : 96 * S ≤ L / x)
    (hc : 0 < c) (hc' : c ≤ 1/400) (hC : 0 ≤ C)
    {H T : ℝ} (hh : 1 ≤ H) (ht : 0 ≤ T) (ht' : T ≤ exp (L/400))
    (hpow : H^7 ≤ exp (c/2 * (96*S))) :
    2 * H * (H^6 * (C * exp (-c * (L / x))) + 2*T^2 * exp (-L/100)) ≤
      (2*C + 4) * exp (-(c/2) * (L / x)) := by
  have hp := hpow.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr (by positivity)))
  have hl : H ≤ exp (c/2 * (L / x)) := (le_self_pow₀ hh (by decide : (7:ℕ) ≠ 0)).trans hp
  have h0 : 0 < x := by linarith
  have hx' : c * (L/x) ≤ L/200 := by
    rw [← mul_div_assoc, div_le_iff₀ h0]
    nlinarith
  have et : T^2 * exp (-L/100) ≤ exp (-c * (L / x)) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht ht' 2) (by positivity)).trans ?_
    rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  have eq : exp (c/2 * (L / x)) * exp (-c * (L / x)) = exp (-(c/2) * (L / x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [add_mul, mul_add]
  refine add_le_add ?_ ?_
  · rw [← eq]
    convert mul_le_mul_of_nonneg_right hp
      (by positivity : 0 ≤ 2*C*exp (-c * (L / x))) using 1 <;> ring
  · rw [← eq]
    convert mul_le_mul_of_nonneg_left
      (mul_le_mul hl et (by positivity) (by positivity)) (by norm_num : (0:ℝ) ≤ 4) using 1; ring


theorem cutoff_log (hX : 2 ≤ X) : 1 / 2 ≤ log X :=
  le_trans (by linarith [Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)] :
    1 / 2 ≤ log 2) (Real.log_le_log (by norm_num) (by exact_mod_cast hX))

theorem uniform_lift (hc : 0 < c) (hc' : c ≤ 1/400) (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D X, cutoffRange N X →
      subgridAt N D X (C * exp (-c * (log N / log X))) →
      comparisonAt N D X ((2*C + 4) * exp (-(c/2) * (log N / log X))) := by
  filter_upwards [eventually_gt_atTop 0, logN_top.eventually (eventually_ge_atTop 1),
    loglogN_top.eventually (power_absorb hc 7), eventually_log_tau _ (by norm_num : (0:ℝ) < 1/400)]
    with N hn hl he ht D X hx hcmp
  have hs := he.1
  have hfr := cutoff_log hx.1
  have hr : 96 * log (log N) ≤ log N / log X := by
    rw [le_div_iff₀ (by linarith : 0 < log X), mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hx.2
  have hp : harmonic N ^ 7 ≤ exp (c / 2 * (96 * log (log N))) := by
    refine le_trans (pow_le_pow_left₀ (by linarith [harmonic_one_le hn]) ?_ _) he.2
    linarith [harmonic_bound hn hl]
  have ht' : tau N ≤ exp (log N / 400) :=
    (Real.log_le_iff_le_exp (tau_pos hn)).mp (by linarith)
  exact (subgrid_transfer hn (by linarith [hx.1] : 1 ≤ X) (by positivity) hcmp).mono
    (lift_decay (Real.log_natCast_nonneg N) hfr hr hc hc' hC (harmonic_one_le hn)
      (tau_nonneg N) ht' hp)

theorem subgrid_direct (hN : 0 < N) (hX : 2 ≤ X)
    (h : 17 * log (X:ℝ)^2 ≤ log N) (D : ℕ) :
    subgridAt N D X (4 * exp (-(1/10) * (log N / log X))) := by
  have hp : 0 < log X := by linarith [cutoff_log hX]
  have hl := Real.log_natCast_nonneg N
  have mono (n : ℕ) (hn : (99/100) * log N ≤ log n) :
      directCost (log n) (log X) ≤ 4 * exp (-(1/10) * (log N / log X)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    field_simp
    linarith
  constructor
  · intro b hb hb'
    have hq := Nat.dvd_of_mem_divisors hb
    have hd := Nat.pos_of_mem_divisors hb
    have hm := Nat.div_pos (Nat.le_of_dvd hN hq) hd
    have e : log (↑(N/b : ℕ) : ℝ) + log b = log N := by
      rw [← Real.log_mul (by positivity) (by positivity), ← Nat.cast_mul, Nat.div_mul_cancel hq]
    have q : 99/100 * log N ≤ log ((N/b : ℕ):ℝ) := by linarith
    have r : 16 * log (X:ℝ)^2 ≤ log ((N/b : ℕ):ℝ) := by nlinarith
    intro f hf
    exact (direct_words hm hX r (fun u => f (record N D u)) (fun u => hf _)).trans
      ((mono _ q).trans (le_mul_of_one_le_left (by positivity) (tau_one_le (by positivity))))
  · exact (direct_termination hN hX (by nlinarith)).trans (mono N (by linarith))

/-- All parts of Theorem 1.2 in the square-root range, with an explicit rate,
uniform even in the cell base. -/
theorem comparison_short :
    ∀ᶠ N : ℕ in atTop, ∀ D X, cutoffRange N X → 17 * log (X:ℝ)^2 ≤ log N →
      comparisonAt N D X (12 * exp (-(1/800) * (log N / log X))) := by
  filter_upwards [uniform_lift (by norm_num : (0:ℝ) < 1/400) le_rfl
    (by norm_num : (0:ℝ) ≤ 4), eventually_gt_atTop 0] with N h hn D X hX hx
  have hp : 0 ≤ log N / log X :=
    div_nonneg (Real.log_natCast_nonneg N) (Real.log_natCast_nonneg X)
  have e : 4 * exp (-(1/10) * (log N / log X)) ≤ 4 * exp (-(1/400) * (log N / log X)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have b := subgrid_direct hn hX.1 hx D
  have h' := h D X hX ⟨fun d hd hq f hf => (b.1 d hd hq f hf).trans
    (mul_le_mul_of_nonneg_left e (tau_nonneg _)), b.2.trans e⟩
  norm_num at h' ⊢
  exact h'

end

end Paper
end PierceResidues
