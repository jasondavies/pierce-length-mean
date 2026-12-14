module

public import PierceLowRun

/-!
# Sharper norm estimates on inputs at small conductors
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d R B j X : ℕ} {ξ T σ M b : ℝ}

variable {ι : Type*} {x : ℝ} {f : Space B}

theorem log_source_total (a : ℕ) (hd : 0 < d) :
    log d = log (a.gcd d) + log (source a d) := by
  have := source_pos a hd
  have := Nat.gcd_pos_of_pos_right a hd
  rw [← log_mul (by positivity) (by positivity),← Nat.cast_mul,source_mul]

theorem bounded.sum (s : Finset ι) {F : ι → Space B} (h : ∀ i ∈ s, bounded x (F i)) :
    bounded x (∑ i ∈ s, F i) := by
  intro d hd
  by_contra hh
  apply hd
  funext v
  rw [row_sum]
  exact sum_eq_zero fun i hi => congrFun (by_contra fun hn => hh (h _ hi _ hn) :
    row (F i) d = 0) v

theorem bounded.smul (hf : bounded x f) (z : ℂ) : bounded x (z • f) := by
  intro d hd
  refine hf d fun h => hd ?_
  funext v
  simp [row_smul,h]

theorem bounded.move_digit (hf : bounded x f) (k : ℕ → ℂ) (ha : 0 < a) (ht : log a ≤ T) :
    bounded (x+T) (transport B a k f) := by
  intro d hne
  have hd' : d ∈ Icc 1 B := by_contra fun hn => hne (row_out _ hn)
  obtain ⟨hd,hb⟩ := mem_Icc.mp hd'
  rw [log_source_total a hd, add_comm]
  refine add_le_add (hf _ fun h => hne ?_) ((log_dvd ha (Nat.gcd_dvd_left ..)).trans ht)
  funext v
  simp [row_transport _ _ _ hd hb,h]

namespace Packet

variable (P : Packet ξ T) {c : ℕ → ℕ → ℂ}

theorem op_size (hf : bounded x f) (c : ℕ → ℕ → ℂ) :
    bounded (x+T) (P.op B c f) := by
  rw [op,LinearMap.sum_apply]
  exact bounded.sum _ fun _ ha => hf.move_digit _ (P.positive ha) (P.top ha)

theorem tight_row (s : Scale ξ T) (hd : 0 < d) (hb : d ≤ B) (hl : log d ≤ 10*T)
    (hc : P.fits c) (f : Space B) :
    powerRow (row (P.op B c f) d) ≤ growth T (5*gamma ξ) *
      ∑ a ∈ P.digits, P.w a * powerRow (row f (source a d)) := by
  have hh : ((channels (ξ := ξ) (T := T) d).card:ℝ) ≤ growth T (gamma ξ) :=
    (Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans (s.tau d hd hl)
  rw [P.op_row c f hd hb, ← P.rowPart_sum hd (fun a => c a d)]
  refine (powerRow_sum ..).trans ((mul_le_mul hh (sum_le_sum fun g _ =>
    P.byGcd_energy s hd g (fun a ha => hc a ha d)
      (fun a => kick a d (row f (source a d))) (fun a => powerRow (row f (source a d)))
      (fun a _ => kick_power a hd _) (fun _ _ => powerRow_nonneg _))
      (sum_nonneg fun _ _ => powerRow_nonneg _) (growth_pos ..).le).trans ?_)
  rw [← mul_sum,P.sum_routes hd,← mul_assoc,growth_mul,show gamma ξ + 4*gamma ξ = 5*gamma ξ by ring]

theorem tight (s : Scale ξ T) (hc : P.fits c) (hf : bounded (3*T) f) :
    ‖P.op B c f‖ ≤ growth T (3*gamma ξ) * ‖f‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (growth_pos ..).le (norm_nonneg _))
  rw [← power_total,mul_pow,growth_pow,← power_total f]
  refine le_trans (sum_le_sum (g := fun d => growth T (5*gamma ξ) *
      ∑ a ∈ P.digits, P.w a * powerRow (row f (source a d))) ?_) ?_
  · intro d hd
    by_cases hh : row (P.op B c f) d = 0
    · rw [hh,powerRow_zero]
      exact mul_nonneg (growth_pos ..).le (sum_nonneg fun _ ha =>
        mul_nonneg (P.nonneg ha) (powerRow_nonneg _))
    exact P.tight_row s (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
      (by linarith [P.op_size hf c d hh,s.time]) hc f
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (P.sum_shift s B
    (fun _ l => powerRow (row f l)) (fun _ _ => powerRow_nonneg _)) (growth_pos ..).le).trans ?_
  simp only [← sum_mul]
  rw [← mul_assoc,growth_mul,show 5*gamma ξ+gamma ξ = (↑(2:ℕ):ℝ)*(3*gamma ξ) by push_cast; ring]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ =>
    mul_le_of_le_one_left (powerRow_nonneg _) P.mass) (growth_pos ..).le

end Packet


end

end Paper
end PierceResidues
