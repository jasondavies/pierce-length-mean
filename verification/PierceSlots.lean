module

public import PierceSieve

/-!
# Harmonic weights of a single bin
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {N X Y R a g h D q m : ℕ} {T ξ : ℝ}

/-- Each digit range has a lower bound on its harmonic mass. Upper bounds
on bin widths are only needed later for the omitted words. -/
structure Slot (ξ T : ℝ) where
  Y : ℕ
  R : ℕ
  pos : 0 < Y
  order : Y < R
  ratio : R ≤ 2*Y
  start : 0.9*T ≤ log Y
  stop : log R ≤ T
  width : 1 ≤ growth T (3*gamma ξ) * binMass Y R

namespace Slot

variable (J : Slot ξ T)

def all := Ico J.Y J.R

def w (a : ℕ) := (1/(a:ℝ))/binMass J.Y J.R

theorem mass_pos : 0 < binMass J.Y J.R :=
  pos_of_mul_pos_right (zero_lt_one.trans_le J.width) (growth_pos ..).le

theorem nonneg (a : ℕ) : 0 ≤ J.w a := div_nonneg (by positivity) J.mass_pos.le

theorem sum_w : ∑ a ∈ J.all, J.w a = 1 := by
  rw [all]
  simp only [w,← sum_div]
  exact div_self J.mass_pos.ne'

theorem positive (ha : a ∈ J.all) : 0 < a := J.pos.trans_le (mem_Ico.mp ha).1

theorem top (ha : a ∈ J.all) : log a ≤ T :=
  (log_le_log (Nat.cast_pos.mpr (J.positive ha))
    (Nat.cast_le.mpr (mem_Ico.mp ha).2.le)).trans J.stop

theorem cap (ha : a ∈ J.all) : J.w a ≤ growth T (3 * gamma ξ) / J.Y := by
  have hp := J.pos
  rw [w,div_le_iff₀ J.mass_pos,div_mul_eq_mul_div]
  exact (one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (mem_Ico.mp ha).1)).trans
    (div_le_div_of_nonneg_right J.width (by positivity))

def split (p : ℕ → Prop) := J.all.filter p

def packet : Packet ξ T where
  Y := J.Y
  digits := J.split (regular ξ T)
  w := J.w
  pos := J.pos
  size := J.start
  support a ha := by
    obtain ⟨ha,ht⟩ := mem_filter.mp ha
    exact ⟨(mem_Ico.mp ha).1,(mem_Ico.mp ha).2.le.trans J.ratio,J.top ha, ht⟩
  weight a ha := ⟨J.nonneg _,J.cap (mem_filter.mp ha).1⟩
  mass := le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => J.nonneg _))
    J.sum_w.le

def rejects := J.all.filter fun a => ¬regular ξ T a

theorem discard (s : Scale ξ T) : ∑ a ∈ J.rejects, J.w a ≤ growth T (-0.019*ξ) := by
  have hp := J.pos.trans J.order
  have he : J.rejects ⊆ (Icc 1 J.R).filter (fun a => ¬regular ξ T a) := by
    intro a ha
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨J.positive ha,(mem_Ico.mp ha).2.le⟩,hp⟩
  simp only [w,← sum_div]
  have hb := (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by positivity)).trans
    (s.discard _ hp J.stop)
  rw [div_eq_mul_inv]
  have hi : (binMass J.Y J.R)⁻¹ ≤ growth T (3*gamma ξ) :=
    (inv_le_iff_one_le_mul₀ J.mass_pos).mpr J.width
  refine (mul_le_mul hb hi (inv_nonneg.mpr J.mass_pos.le) (growth_pos ..).le).trans ?_
  rw [growth_mul]
  exact (growth_le s.time).mpr (by linarith [s.gamma_le,s.rho_le,s.pos])

end Slot

structure SieveScale (N : ℕ) (ξ T : ℝ) : Prop extends MomentScale ξ T where
  number : 0 < N
  level : log N ≤ T^50
  saving : 16 * gcdRate N 0.001 ≤ gamma ξ*T

theorem sieve_eventually (hx : Tiny ξ) : ∀ᶠ N : ℕ in atTop, ∀ T,
    exp (0.04 * log (log N)) ≤ T → SieveScale N ξ T := by
  obtain ⟨y,hy⟩ := eventually_atTop.mp (moments_eventually hx)
  filter_upwards [fixed_growth (show 0 < gamma ξ / 8000 by have := hx.gamma_pos; positivity),
    eventually_gt_atTop 0,logN_top.eventually (eventually_ge_atTop 1),
    (scale_top (by norm_num : (0:ℝ) < 0.04)).eventually (eventually_ge_atTop y)] with
    N hg hn hl hh T ht
  have h := hy T (hh.trans ht)
  refine ⟨h,hn,?_,?_⟩
  · have hh1 := log_le_log (exp_pos _) ht
    rw [log_exp] at hh1
    rw [← log_le_log_iff (by linarith) (pow_pos h.time _), log_pow]
    push_cast
    linarith [log_nonneg (by linarith [h.large] : 1 ≤ T)]
  · linarith [hg T ht,log_nonneg (by linarith [h.large] : 1 ≤ 1+T)]

end

end Paper
end PierceResidues
