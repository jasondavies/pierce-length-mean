module

public import PiercePrices

/-!
# From bin estimates to ordered averages by convexity
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {ι : Type*} {B a d m k j : ℕ} {T ξ β X : ℝ}

def plusOnly (ξ T : ℝ) (a d : ℕ) :=
  Last ξ T a d ∧ 0.899*T ≤ log (a.gcd d)

theorem plus_previous (hd : 0 < d) (h : plusOnly ξ T a d) :
    a.gcd d ∈ previous ξ T d := by
  have h1 := regular_dvd h.1.pos h.1.test (Nat.gcd_dvd_left a d)
  exact mem_filter.mpr ⟨mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right a d,hd.ne'⟩,h1.1⟩,h1,h.2,
    (log_dvd h.1.pos (Nat.gcd_dvd_left ..)).trans h.1.top⟩

namespace Packet

variable (P : Packet ξ T) {c : ℕ → ℕ → ℂ}

def leading (c : ℕ → ℕ → ℂ) := ∀ a ∈ P.digits, ∀ d > 0, c a d ≠ 0 → plusOnly ξ T a d

theorem parts_plus (hc : P.leading c) (f : Space B) (hd : 0 < d) (hb : d ≤ B) :
    ∑ k ∈ previous ξ T d, P.parts c f d k = row (P.op B c f) d := by
  rw [← P.parts_sum c f hd hb]
  refine sum_subset (filter_subset ..) fun k _ hk => ?_
  refine sum_eq_zero fun a ha => ?_
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  have hz : c a d = 0 := by
    by_contra hn
    exact hk (he ▸ plus_previous hd (hc _ ha _ hd hn))
  simp only [hz,zero_smul]

theorem parts_phased (c : ℕ → ℕ → ℂ) (f : Space B) (hd : 0 < d) (hk : k ∈ previous ξ T d) :
    phased k (P.parts c f d k) := by
  have h1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_filter.mp hk).1).1
  refine phased_sum h1 ?_
  intro a ha
  rw [← (mem_filter.mp ha).2]
  exact phased_smul (phased_kick _ hd _) _

theorem prior (h : Scale ξ T) (hb : log B ≤ T^50) (hc : P.fits c) (hp : P.leading c)
    {f : Space B} (hx : ‖f‖ ≤ X) : Prior ξ T (P.op B c f) X := by
  have e := pow_le_pow_left₀ (norm_nonneg _) hx 2
  refine ⟨(P.energy h hb hc f).trans (mul_le_mul ((growth_le h.time).mpr
    (by linarith [h.pos])) e (sq_nonneg _) (growth_pos ..).le),
    (survey_packet h hb P hc f).trans (mul_le_mul ((growth_le h.time).mpr (by norm_num)) e
      (sq_nonneg _) (growth_pos ..).le),
    P.parts c f, fun d hd => P.parts_plus hp f (mem_Icc.mp hd).1 (mem_Icc.mp hd).2,
    fun d hd _ hk => P.parts_phased c f (mem_Icc.mp hd).1 hk, ?_⟩
  refine le_trans (sum_le_sum fun d _ =>
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => powerRow_nonneg _)) ?_
  refine (P.parts_energy h hc f).trans ?_
  exact mul_le_mul ((growth_le h.time).mpr (by linarith [h.sizes.1,h.sizes.2,h.pos])) e
    (sq_nonneg _) (growth_pos ..).le

end Packet

structure Blend (s : Finset ι) (c : ι → ℂ) : Prop where
  cap : ∑ i ∈ s, ‖c i‖ ≤ 1

namespace Blend

variable {s : Finset ι} {c : ι → ℂ}

theorem row_bound (h : Blend s c) (f : ι → Row d) :
    powerRow (∑ i ∈ s, c i • f i) ≤ ∑ i ∈ s, ‖c i‖ * powerRow (f i) :=
  (powerRow_weighted s f _ (fun _ _ => norm_nonneg _) c (fun _ _ => le_rfl)).trans
    (mul_le_of_le_one_left (sum_nonneg fun _ _ =>
      mul_nonneg (norm_nonneg _) (powerRow_nonneg _)) h.cap)

theorem sum_bound (h : Blend s c) {F : ι → ℝ} (hx : 0 ≤ X) (hh : ∀ i ∈ s, F i ≤ X) :
    ∑ i ∈ s, ‖c i‖ * F i ≤ X := by
  refine le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hh i hi) (norm_nonneg _)) ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left hx h.cap

theorem row_total (h : Blend s c) (f : ι → Space B) :
    ‖∑ i ∈ s, c i • f i‖^2 ≤ ∑ i ∈ s, ‖c i‖ * ‖f i‖^2 := by
  simp_rw [← power_total]
  simp only [mul_sum]
  rw [sum_comm (s := s)]
  refine sum_le_sum fun d _ => ?_
  have e : row (∑ i ∈ s, c i • f i) d = ∑ i ∈ s, c i • row (f i) d := by
    funext; simp only [row_sum, row_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [e]
  exact h.row_bound _

theorem survey_sum (h : Blend s c) (ξ T : ℝ) (f : ι → Row d) :
    survey ξ T (∑ i ∈ s, c i • f i) ≤ ∑ i ∈ s, ‖c i‖ * survey ξ T (f i) := by
  have aux (β : ℝ) (r : ℕ → ℕ) :
      sliceCost ξ T β r (∑ i ∈ s, c i • f i) ≤ ∑ i ∈ s, ‖c i‖ * sliceCost ξ T β r (f i) := by
    simp only [sliceCost,sliceRow_sum,sliceRow_smul,mul_sum]
    rw [sum_comm (s := s)]
    exact sum_le_sum fun _ _ => h.row_bound _
  simp only [survey,mul_add,sum_add_distrib]
  refine add_le_add (aux ..) ?_
  simp only [mul_sum]
  rw [sum_comm (s := s)]
  exact sum_le_sum fun _ _ => aux ..

theorem prior (h : Blend s c) {f : ι → Space B}
    (hf : ∀ i ∈ s, Prior ξ T (f i) X) : Prior ξ T (∑ i ∈ s, c i • f i) X := by
  have h0 : ∀ d, row (∑ i ∈ s, c i • f i) d = ∑ i ∈ s, c i • row (f i) d := by
    intro d
    funext; simp only [row_sum, row_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hx (b : ℝ) := mul_nonneg (growth_pos T b).le (sq_nonneg X)
  refine ⟨(h.row_total f).trans (h.sum_bound (hx _) fun i hi => (hf i hi).norm), ?_, ?_⟩
  · simp_rw [h0]
    refine le_trans (sum_le_sum fun _ _ => h.survey_sum ..) ?_
    rw [sum_comm]
    simp only [← mul_sum]
    exact h.sum_bound (hx _) fun i hi => (hf i hi).proj
  · choose! q hq hp he using fun i hi => (hf i hi).split
    refine ⟨fun d k => ∑ i ∈ s, c i • q i d k, ?_, ?_, ?_⟩
    · intro d hd
      rw [sum_comm,h0]
      exact sum_congr rfl fun i hi => by rw [← smul_sum, hq i hi d hd]
    · intro d hd k hk
      exact phased_sum (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_filter.mp hk).1).1)
        fun i hi => phased_smul (hp i hi _ hd _ hk) _
    · refine le_trans (sum_le_sum fun d _ => sum_le_sum fun k _ =>
        h.row_bound (fun i => q i d k)) ?_
      simp only [sum_comm (s := previous ξ T _) (t := s)]
      rw [sum_comm]
      simp only [← mul_sum]
      exact h.sum_bound (hx _) he

end Blend

end

end Paper
end PierceResidues
