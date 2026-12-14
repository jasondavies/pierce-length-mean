module

public import PierceRestrict

/-!
# A norm bound for the triangular matrix of low conductors
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {B d g : ℕ} {T ξ W : ℝ}

theorem divisor_columns (h : Scale ξ T) (B : ℕ) {F : ℕ → ℝ} (hp : ∀ d, 0 ≤ F d) :
    ∑ d ∈ Icc 1 B, ∑ g ∈ d.divisors, toll T g * F (d/g) ≤
      growth T (gamma ξ) * ∑ m ∈ Icc 1 B, F m := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_toll h B)
    (sum_nonneg fun _ _ => hp _))
  rw [sum_sigma',sum_mul_sum,← sum_product']
  have prop : ∀ p ∈ (Icc 1 B).sigma Nat.divisors,
      0 < p.1 ∧ p.1 ≤ B ∧ p.2 ∣ p.1 := by
    intro p ht
    obtain ⟨hd,hg⟩ := mem_sigma.mp ht
    exact ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2,Nat.dvd_of_mem_divisors hg⟩
  refine sum_injected (fun p => (p.2,p.1 / p.2)) ?_ ?_ (fun _ _ => le_rfl)
    (fun _ _ => mul_nonneg (toll_nonneg ..) (hp _))
  · intro p ht
    obtain ⟨hd,hb,hg⟩ := prop p ht
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hg hd,(Nat.le_of_dvd hd hg).trans hb⟩,
      mem_Icc.mpr ⟨quotient_pos hd hg,(Nat.div_le_self ..).trans hb⟩⟩
  · rintro ⟨d,g⟩ hd ⟨e,j⟩ he eq
    obtain ⟨rfl,eq'⟩ := Prod.mk.inj eq
    have hn : d = e := (Nat.mul_div_cancel' (prop _ hd).2.2).symm.trans
      ((congrArg (g*·) eq').trans (Nat.mul_div_cancel' (prop _ he).2.2))
    subst e
    rfl

theorem low_matrix (h : Scale ξ T) (f k : Space B) (hw : 0 ≤ W)
    (hs : ∀ d, 0 < d → d ≤ B → high T d → row k d = 0)
    (he : ∀ d, 0 < d → d ≤ B → ¬high T d → ∃ M : ℕ → Row d,
      row k d = ∑ g ∈ d.divisors, M g ∧
      ∀ g ∈ d.divisors, powerRow (M g) ≤ W^2/g * powerRow (row f (d/g))) :
    ‖k‖ ≤ growth T (gamma ξ) * W * ‖f‖ := by
  have hn := growth_pos T (gamma ξ)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← power_total, mul_pow,mul_pow,← power_total f]
  let F (d : ℕ) := powerRow (row f d)
  have hp : ∀ d, 0 ≤ F d := fun _ => powerRow_nonneg _
  let K (d : ℕ) := ∑ g ∈ d.divisors, toll T g * F (d/g)
  have hn' : ∀ d, 0 ≤ K d := fun _ =>
    sum_nonneg fun _ _ => mul_nonneg (toll_nonneg ..) (hp _)
  refine le_trans (sum_le_sum (g := fun d => growth T (gamma ξ)*(W^2*K d)) ?_) ?_
  · intro d hd
    obtain ⟨hd,hb⟩ := mem_Icc.mp hd
    by_cases ht : high T d
    · rw [hs d hd hb ht,powerRow_zero]
      exact mul_nonneg hn.le (mul_nonneg (sq_nonneg _) (hn' _))
    · obtain ⟨M,heq,hM⟩ := he d hd hb ht
      rw [heq]
      have hl : log d ≤ 0.05*T := le_of_not_gt ht
      refine (powerRow_sum ..).trans (mul_le_mul
        (h.tau d hd (by linarith [h.time])) ?_ (sum_nonneg fun _ _ => powerRow_nonneg _) hn.le)
      unfold K
      rw [mul_sum]
      refine sum_le_sum fun g hg => (hM g hg).trans (le_of_eq ?_)
      have hg' := (log_dvd hd (Nat.dvd_of_mem_divisors hg)).trans hl
      rw [toll,ite_eq_left (show log g ≤ T by linarith [h.time])]
      unfold F
      ring
  · rw [← mul_sum,← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (divisor_columns h B hp) (sq_nonneg _)) hn.le) (le_of_eq ?_)
    unfold F
    ring

theorem rowSum_sq (hd : 0 < d) (f : Row d) : ‖rowSum f‖^2 ≤ (d:ℝ) * powerRow f := by
  have := NeZero.mk hd.ne'
  unfold rowSum powerRow
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2) ?_
  have he := sum_mul_sq_le_sq_mul_sq (unitsAt d) (fun _ => (1:ℝ)) (fun x => ‖f x‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one, unitsAt_all,card_univ,
    ZMod.card_units_eq_totient] at he
  rw [unitsAt_all]
  exact he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le _))
    (sum_nonneg fun _ _ => sq_nonneg _))

theorem phase_power (hd : 0 < d) (z : ℂ) : powerRow (phaseRow d z) ≤ (d:ℝ)*‖z‖^2 := by
  have := NeZero.mk hd.ne'
  simp only [powerRow,phaseRow,norm_mul,phase_norm,one_mul,sum_const,nsmul_eq_mul,unitsAt_all,
    card_univ,ZMod.card_units_eq_totient]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le _)) (sq_nonneg _)

end

end Paper
end PierceResidues
