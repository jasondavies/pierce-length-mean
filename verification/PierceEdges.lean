module

public import PierceAggregate
public import PierceOrdered

/-!
# Removing a bounded divisor at each step
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a : ℕ} {ξ T : ℝ}

def residual (r : Div n) := n / r.val

theorem div_base (r : Div n) : 0 < n := Nat.pos_of_ne_zero (Nat.mem_divisors.mp r.prop).2

theorem residual_pos (r : Div n) : 0 < residual r := quotient_pos (div_base r) r.dvd

theorem residual_dvd (r : Div n) : residual r ∣ n := Nat.div_dvd_of_dvd r.dvd

def cuts (ξ T : ℝ) (r : Div n) :=
  (residual r).divisors.filter fun h : ℕ => log h ≤ rho ξ*T

abbrev Edge (n : ℕ) (ξ T : ℝ) := Σ r : Div n, ↥(cuts ξ T r)

namespace Edge

variable (e : Edge n ξ T)

def src := e.1
def h := e.2.val
def den := residual e.src

theorem dvd : e.h ∣ e.den := Nat.dvd_of_mem_divisors (mem_filter.mp e.2.prop).1

theorem factor : e.h ∣ n := e.dvd.trans (residual_dvd _)

theorem cap : log e.h ≤ rho ξ*T := (mem_filter.mp e.2.prop).2

theorem positive : 0 < e.h := Nat.pos_of_dvd_of_pos e.dvd (residual_pos _)

def dst : Div n := ⟨e.src.val * e.h, Nat.mem_divisors.mpr
  ⟨(Nat.dvd_div_iff_mul_dvd e.src.dvd).mp e.dvd,(div_base e.src).ne'⟩⟩

theorem finish (ha : stepFactor a e.src = e.h) : e.dst = newIndex a e.src :=
  Subtype.ext (congrArg (e.src.val * ·) ha.symm)

theorem divide : residual e.dst = e.den / e.h := (Nat.div_div_eq_div_mul ..).symm

def prob := share e.den e.h

theorem prob_nonneg : 0 ≤ e.prob := share_nonneg ..

end Edge

theorem cuts_prob (ξ T : ℝ) (r : Div n) :
    ∑ h ∈ cuts ξ T r, share (residual r) h ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => share_nonneg ..)).trans
    (share_sum (residual_pos r)).le

theorem cuts_cost (ξ T : ℝ) (r : Div n) (hd : n ∣ N) (hp : 0 < N) :
    ∑ h ∈ cuts ξ T r, 1/(h:ℝ) ≤ harmonic N := by
  unfold harmonic
  refine sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) (fun _ _ _ => by positivity)
  have d := Nat.dvd_of_mem_divisors (mem_filter.mp hh).1
  exact Nat.mem_divisors.mpr ⟨d.trans ((residual_dvd r).trans hd),hp.ne'⟩

theorem cuts_card (ξ T : ℝ) (r : Div n) :
    ((cuts ξ T r).card:ℝ) ≤ growth T (rho ξ) := by
  refine le_trans (b := (⌊growth T (rho ξ)⌋₊:ℝ)) ?_ (Nat.floor_le (growth_pos ..).le)
  rw [Nat.cast_le]
  refine le_trans (card_le_card (t := Icc 1 ⌊growth T (rho ξ)⌋₊) ?_) (by simp)
  intro h hh
  obtain ⟨hh,hc⟩ := mem_filter.mp hh
  have hp := Nat.pos_of_mem_divisors hh
  exact mem_Icc.mpr ⟨hp,Nat.le_floor ((log_growth hp).mpr hc)⟩

def flow (ξ T : ℝ) (u : Div n → ℝ) :=
  Fourier.charge (Edge.dst (n := n) (ξ := ξ) (T := T)) (fun e => e.prob * u e.src)

theorem flow_nonneg (ξ T : ℝ) {u : Div n → ℝ} (hu : ∀ r, 0 ≤ u r) (r : Div n) :
    0 ≤ flow ξ T u r :=
  sum_nonneg fun e _ => mul_nonneg e.prob_nonneg (hu _)

theorem flow_total (ξ T : ℝ) {u : Div n → ℝ} (hu : ∀ r, 0 ≤ u r) :
    ∑ r, flow ξ T u r ≤ ∑ r, u r := by
  rw [flow,Fourier.charge_total,Fintype.sum_sigma]
  refine sum_le_sum fun r _ => ?_
  change ∑ h : ↥(cuts ξ T r), share (residual r) h.val * u r ≤ u r
  rw [← sum_mul,sum_coe_sort]
  exact mul_le_of_le_one_left (hu _) (cuts_prob ..)

theorem edge_cost {u : Div n → ℝ} (hu : ∀ r, 0 ≤ u r) (hd : n ∣ N) (hp : 0 < N) :
    ∑ e : Edge n ξ T, u e.src / e.h ≤ harmonic N * ∑ r, u r := by
  rw [Fintype.sum_sigma,mul_sum]
  refine sum_le_sum fun r _ => ?_
  change ∑ h : ↥(cuts ξ T r), u r / h.val ≤ harmonic N * u r
  simp only [div_eq_mul_inv,← mul_sum]
  rw [mul_comm,sum_coe_sort (cuts ξ T r) (fun h : ℕ => (h:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using cuts_cost ξ T r hd hp) (hu _)

theorem edge_count {u : Div n → ℝ} (hu : ∀ r, 0 ≤ u r) :
    ∑ e : Edge n ξ T, u e.src ≤ growth T (rho ξ) * ∑ r, u r := by
  rw [Fintype.sum_sigma,mul_sum]
  refine sum_le_sum fun r _ => ?_
  change ∑ _ : ↥(cuts ξ T r), u r ≤ growth T (rho ξ) * u r
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (cuts_card ..) (hu _)


end

end Paper
end PierceResidues
