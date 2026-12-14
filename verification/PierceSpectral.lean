module

public import PierceAttenuation

/-!
# Combining the two estimates for the first gcd
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter

noncomputable section

open PierceResidues.Fourier

variable {ξ T : ℝ} {l m g : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

theorem rate_bound_nonneg (d : Alphabet m X) (n r : ℕ) (T : ℝ) :
    0 ≤ d.bound n r (Threshold T) := by
  have := threshold_pos T
  unfold Alphabet.bound
  positivity

/-- A common bound for both possible sizes of the first gcd. -/
theorem two_energy [NeZero m] [NeZero l] [NeZero g]
    (h : MomentScale ξ T) (hl : l ∣ m) (hm : m = g*l)
    (lo : 0.05*T < log m) (hu : log m ≤ T^50)
    (p : Alphabet l X) (q : Alphabet m Y) (hp : Economical ξ T p) (hq : Economical ξ T q)
    (h1 : log g < 0.001*T → 0 < p.Z ∧ 0.0001*T ≤ log p.Z)
    (h2 : 0 < q.Z ∧ 0.0001*T ≤ log q.Z) (f : Row l) :
    Fourier.energy (twoBlocks hl p q f) ≤ growth T (-cutRate) * Fourier.energy f := by
  have mp := NeZero.pos m
  have gp := NeZero.pos g
  have lp := NeZero.pos l
  have lo' : 0.001*T ≤ log m := by linarith [h.time]
  by_cases hg : log g < 0.001*T
  · have hgt : 0.001*T ≤ log l := by
      rw [hm, Nat.cast_mul, log_mul (by positivity) (by positivity)] at lo
      linarith [h.time]
    have le : log l ≤ log m := log_le_log (by positivity)
      (Nat.cast_le.mpr (Nat.le_of_dvd mp hl))
    obtain ⟨r,hr,er⟩ := coset_bound h lp hgt (le.trans hu) p hp (h1 hg).1 (h1 hg).2
    obtain ⟨s,hs,es⟩ := coset_bound h mp lo' hu q hq h2.1 h2.2
    have h3 := density_factor h.toScale mp lo' hu
      (er.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left le (by norm_num))))
    have h4 := density_factor h.toScale mp lo' hu es
    have := rate_bound_nonneg p l r T
    have := rate_bound_nonneg q m s T
    exact (small_gcd hl p q r s hr hs _ (threshold_pos T) f).trans
      (small_numeric h.toScale (economical_sq p hp) (economical_sq q hq) h3 h4
        (sq_nonneg _) (by positivity) (by positivity) (Fourier.energy_nonneg _))
  · have hgu := h.mono hu gp (Nat.le_of_dvd mp (by rw [hm]; exact dvd_mul_right ..))
    obtain ⟨r,hr,er⟩ := coset_bound h gp (le_of_not_gt hg) hgu q hq h2.1 h2.2
    have h3 := diagonal_factor h.toScale gp (le_of_not_gt hg) hgu er
    have := rate_bound_nonneg q g r T
    exact (large_gcd hl p q hm r hr _ (threshold_pos T) f).trans
      (large_numeric h.toScale (economical_sq p hp) (economical_sq q hq) h3
        (sq_nonneg _) (by positivity) (Fourier.energy_nonneg _))

end

end Paper
end PierceResidues
