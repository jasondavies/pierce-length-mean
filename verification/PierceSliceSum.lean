module

public import PierceTarget

/-!
# The summed projection estimate (Lemma 3.3)
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {B a d m k D : ℕ} {T ξ β : ℝ} {r : ℕ → ℕ}

def sliceCost (ξ T β : ℝ) (r : ℕ → ℕ) (f : Row d) :=
  ∑ D ∈ targets ξ T β r d, powerRow (sliceRow D (r D) f)

def sliceBudget (ξ T β : ℝ) (r : ℕ → ℕ) (a : ℕ) (f : Row m) :=
  growth T (-β/2 + 2*gamma ξ) * powerRow f +
    ∑ k ∈ targets ξ T (β/2) r m,
      if a.Coprime k then powerRow (sliceRow k (phaseIndex r k a).val f) else 0

theorem sliceBudget_nonneg (ξ T β : ℝ) (r : ℕ → ℕ) (a : ℕ) (f : Row m) :
    0 ≤ sliceBudget ξ T β r a f :=
  add_nonneg (mul_nonneg (growth_pos ..).le (powerRow_nonneg _)) (sum_nonneg fun _ _ =>
    ite_nonneg (powerRow_nonneg _) le_rfl)

theorem totient_decay (h : Scale ξ T) (hk : 0 < k) (hx : log k ≤ T)
    (hl : β*T ≤ log k) :
    1 / (k.totient:ℝ)^2 ≤ growth T (-β + 2*gamma ξ) := by
  have h1 : (1:ℝ) ≤ k.totient := by exact_mod_cast Nat.totient_pos.mpr hk
  have h2 : 1 ≤ growth T (gamma ξ) := growth_one h.time.le h.gamma_pos.le
  have h3 := h.phi k hk (hx.trans (by linarith [h.big,h.time]))
  have h4 := (growth_lower hk).mpr hl
  have hp : (0:ℝ) < k.totient := by linarith
  calc
    _ ≤ 1 / (k.totient:ℝ) := div_le_div_of_nonneg_left zero_le_one hp (by nlinarith)
    _ = (1 / (k:ℝ)) * (k / (k.totient:ℝ)) := by field_simp
    _ ≤ 1 / growth T β * growth T (gamma ξ) :=
      mul_le_mul (one_div_le_one_div_of_le (growth_pos ..) h4) h3 (by positivity)
        (by have := growth_pos T β; positivity)
    _ ≤ _ := by
      rw [one_div, growth_inv, growth_mul]
      exact (growth_le h.time).mpr (by linarith [h.gamma_pos])

theorem slice_charge (h : Scale ξ T) (hd : 0 < d) (hp : Projector ξ T β d D)
    (hr : stablePhase r D) (a : ℕ) (f : Row (source a d)) :
    powerRow (sliceRow D (r D) (kick a d f)) ≤
      (a.gcd d:ℝ) * sliceBudget ξ T β r a f := by
  let b := D.gcd (a.gcd d)
  let k := D/b
  have hb : b ∣ D := Nat.gcd_dvd_left ..
  have hk : k ∣ D := Nat.div_dvd_of_dvd hb
  have bp := Nat.pos_of_dvd_of_pos hb hp.pos
  have kp := Nat.pos_of_dvd_of_pos hk hp.pos
  obtain ⟨ha,hm,hq⟩ := kick_slice hd hp hr a f
  refine hq.trans ?_
  rw [show (a.gcd d:ℝ) / b.totient ^ 2 = a.gcd d * (1 / (b.totient:ℝ)^2)
    by rw [mul_one_div], mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold sliceBudget
  by_cases h1 : β/2*T ≤ log b
  · refine le_trans (mul_le_mul (totient_decay h bp ((log_dvd hp.pos hb).trans hp.top) h1)
      (slice_contract (source_pos _ hd) hm _ f) (powerRow_nonneg _) (growth_pos ..).le) ?_
    rw [neg_div]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => ite_nonneg (powerRow_nonneg _) le_rfl)
  · have he : log D = log b + log k := by
      rw [← log_mul (by positivity) (by positivity), ← Nat.cast_mul, Nat.mul_div_cancel' hb]
    have ht : k ∈ targets ξ T (β/2) r (source a d) :=
      (mem_targets (source_pos a hd)).mpr
        ⟨⟨hm,hp.sf.squarefree_of_dvd hk,eligible_dvd hp.pos hp.use hk,
          by linarith [hp.low],(log_dvd hp.pos hk).trans hp.top⟩,hr.down hk⟩
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (growth_pos ..).le (powerRow_nonneg _)))
    refine le_trans ?_ (single_le_sum (fun _ _ => ite_nonneg (powerRow_nonneg _) le_rfl) ht)
    rw [ite_eq_left ha]
    have h2 : 1 ≤ (b.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr bp
    exact mul_le_of_le_one_left (powerRow_nonneg _) (by rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ h2))


namespace Packet

variable (P : Packet ξ T)

theorem slice_row (h : Scale ξ T) (hd : 0 < d) (hl : log d ≤ T^50) (hb : d ≤ B)
    {c : ℕ → ℕ → ℂ} (hc : P.fits c) (f : Space B) (β : ℝ) (r : ℕ → ℕ) :
    sliceCost ξ T β r (row (P.op B c f) d) ≤
      growth T (112*ξ) * ∑ a ∈ P.digits, P.w a *
        sliceBudget ξ T β r a (row f (source a d)) := by
  let X := ∑ a ∈ P.digits, P.w a * sliceBudget ξ T β r a (row f (source a d))
  have hx : 0 ≤ X := sum_nonneg fun a ha => mul_nonneg (P.nonneg ha) (sliceBudget_nonneg ..)
  refine le_trans (sum_le_sum (g := fun _ => growth T (58*ξ)*X) ?_) ?_
  · intro D hD
    obtain ⟨hp,hr⟩ := (mem_targets hd).mp hD
    rw [P.op_row c f hd hb, sliceRow_sum]
    simp only [sliceRow_smul]
    exact P.row_energy h hd hl (fun a ha => hc a ha d) _
      (fun a => sliceBudget ξ T β r a (row f (source a d)))
      (fun a _ => slice_charge h hd hp hr a _) (fun _ _ => sliceBudget_nonneg ..)
  · rw [sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hx
    refine (mul_le_mul_of_nonneg_right (targets_count h hd hl β r) (growth_pos ..).le).trans
      (le_of_eq ?_)
    rw [growth_mul]
    congr 1
    ring

theorem budget_mean (h : Scale ξ T) (hm : 0 < m) (hl : log m ≤ T^50)
    (hb : β ≤ 0.70) (r : ℕ → ℕ) (f : Row m) :
    ∑ a ∈ P.digits, P.w a * sliceBudget ξ T β r a f ≤
      growth T (-β/2 + 60*ξ) * powerRow f := by
  let R := targets ξ T (β/2) r m
  have hn := powerRow_nonneg f
  simp only [sliceBudget, mul_add, sum_add_distrib, mul_sum]
  rw [← sum_mul, sum_comm]
  have h1 : (∑ a ∈ P.digits, P.w a) * (growth T (-β/2+2*gamma ξ) * powerRow f) ≤
      growth T (-β/2+59*ξ) * powerRow f := by
    exact (mul_le_of_le_one_left (mul_nonneg (growth_pos ..).le hn) P.mass).trans
      (mul_le_mul_of_nonneg_right ((growth_le h.time).mpr
        (by linarith [h.sizes.1,h.sizes.2,h.pos])) hn)
  have h2 : ∑ k ∈ R, ∑ a ∈ P.digits, P.w a * (if a.Coprime k then
        powerRow (sliceRow k (phaseIndex r k a).val f) else 0) ≤
      growth T (-β/2+59*ξ) * powerRow f := by
    refine le_trans (sum_le_sum (g := fun _ => growth T (-(β/2)+5*gamma ξ) * powerRow f) ?_) ?_
    · intro k hk
      obtain ⟨hp,hr⟩ := (mem_targets hm).mp hk
      simp only [mul_ite, mul_zero, ← sum_filter]
      exact phase_price h P hp (by linarith) hr hm f
    · rw [sum_const,nsmul_eq_mul,← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hn
      refine (mul_le_mul_of_nonneg_right (targets_count h hm hl (β/2) r)
        (growth_pos ..).le).trans ?_
      rw [growth_mul]
      exact (growth_le h.time).mpr (by linarith [h.sizes.1,h.sizes.2])
  refine le_trans (add_le_add h1 h2) ?_
  rw [← two_mul,← mul_assoc]
  have he : 2 ≤ growth T ξ := le_trans (le_trans (by linarith [h.large]) h.cheap)
    ((growth_le h.time).mpr (h.sizes.1.trans h.sizes.2))
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right he (growth_pos ..).le).trans ?_) hn
  rw [growth_mul]
  exact (growth_le h.time).mpr (by linarith)

theorem projection (h : Scale ξ T) (hb : log B ≤ T^50) (hl : 0.02 ≤ β) (ht : β ≤ 0.70)
    {c : ℕ → ℕ → ℂ} (hc : P.fits c) (f : Space B) (r : ℕ → ℕ) :
    ∑ d ∈ Icc 1 B, sliceCost ξ T β r (row (P.op B c f) d) ≤
      growth T (-β/3) * ‖f‖^2 := by
  rw [← power_total f]
  refine le_trans (sum_le_sum (fun d hd => P.slice_row h (mem_Icc.mp hd).1
    (h.mono hb (mem_Icc.mp hd).1 (mem_Icc.mp hd).2) (mem_Icc.mp hd).2 hc f β r)) ?_
  rw [← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (P.sum_shift h B
    (fun a m => sliceBudget ξ T β r a (row f m)) (fun _ _ => sliceBudget_nonneg ..))
      (growth_pos ..).le) ?_
  rw [← mul_assoc, growth_mul, mul_sum, mul_sum]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hm,hq⟩ := mem_Icc.mp hm
  refine (mul_le_mul_of_nonneg_left (P.budget_mean h hm (h.mono hb hm hq) ht r (row f m))
    (growth_pos ..).le).trans ?_
  rw [← mul_assoc, growth_mul]
  exact mul_le_mul_of_nonneg_right
    ((growth_le h.time).mpr (by linarith [h.small,h.sizes.1,h.sizes.2])) (powerRow_nonneg _)

end Packet

end

end Paper
end PierceResidues
