module

public import PierceSmooth

/-!
# Partial summation on a progression with harmonic weights
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter ZMod
open scoped Classical

noncomputable section

variable {Y R D m : ℕ}

def line (D m v a : ℕ) := D ∣ a ∧ a / D ≡ v [MOD m]

theorem line_initial (hd : 0 < D) (hm : 0 < m) (hr : 0 < R) (v : ℕ) :
    |(∑ a ∈ Ico 1 R, if line D m v a then (1:ℝ) else 0) - (R:ℝ) / (D*m)| ≤ 1 := by
  have eq : ((Ico 1 R).filter (line D m v)).card =
      ((sample R D).filter (fun k => k ≡ v [ZMOD (m:ℤ)])).card := by
    refine card_bij (fun a _ => ((a / D:ℕ):ℤ)) ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha,hdv,he⟩ := mem_filter.mp ha
      obtain ⟨hp,hl⟩ := mem_Ico.mp ha
      exact mem_filter.mpr ⟨(mem_sample hd).mpr ⟨by exact_mod_cast quotient_pos hp hdv,by
        exact_mod_cast (Nat.mul_div_cancel' hdv).trans_lt hl⟩, Int.natCast_modEq_iff.mpr he⟩
    · intro a ha b hb he
      exact (Nat.mul_div_cancel' (mem_filter.mp ha).2.1).symm.trans
        ((congrArg (D*·) (Int.natCast_inj.mp he)).trans
          (Nat.mul_div_cancel' (mem_filter.mp hb).2.1))
    · intro k hk
      obtain ⟨hk,hc⟩ := mem_filter.mp hk
      obtain ⟨hp,hl⟩ := (mem_sample hd).mp hk
      lift k to ℕ using hp.le
      have ep : 0 < k := by exact_mod_cast hp
      refine ⟨D*k,mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hd ep,by exact_mod_cast hl⟩,
        dvd_mul_right ..,?_⟩,by rw [Nat.mul_div_cancel_left _ hd]⟩
      rw [Nat.mul_div_cancel_left _ hd]
      exact Int.natCast_modEq_iff.mp hc
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,eq]
  exact progression hr hd hm _

theorem abel_limit (hy : 1 ≤ Y) (hr : Y ≤ R) (f : ℕ → ℝ)
    (hf : ∀ n ≥ Y, |∑ a ∈ Ico Y n, f a| ≤ 2) :
    |∑ a ∈ Ico Y R, f a / a| ≤ 2 / Y := by
  have h : |(∑ a ∈ Ico Y R, f a / a) - (∑ a ∈ Ico Y R, f a) / R| ≤
      2 / Y - 2 / R := by
    induction R,hr using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (hy.trans hn)
      have ha : 0 ≤ 1/(n:ℝ)-1/(n+1:ℝ) := sub_nonneg.mpr (by gcongr; linarith)
      have hb := mul_le_mul_of_nonneg_right (hf (n+1) (Nat.le_succ_of_le hn)) ha
      rw [← abs_of_nonneg ha, ← abs_mul,abs_of_nonneg ha,sum_Ico_succ_top hn] at hb
      rw [sum_Ico_succ_top hn, sum_Ico_succ_top hn, Nat.cast_succ]
      refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_add_le ..).trans
        ((add_le_add ih hb).trans ?_))
      · ring
      · exact le_of_eq (by ring)
  have h1 : |(∑ a ∈ Ico Y R, f a) / R| ≤ 2 / R := by
    rw [abs_div,abs_of_nonneg (show (0:ℝ) ≤ (R:ℝ) by positivity)]
    exact div_le_div_of_nonneg_right (hf _ hr) (by positivity)
  exact le_trans (le_of_eq (congrArg abs (sub_add_cancel _ _).symm))
    ((abs_add_le ..).trans ((add_le_add h h1).trans (sub_add_cancel ..).le))

def binMass (Y R : ℕ) := ∑ a ∈ Ico Y R, (1:ℝ)/a

theorem line_abel (hd : 0 < D) (hm : 0 < m) (hy : 1 ≤ Y) (hr : Y ≤ R) (v : ℕ) :
    |(∑ a ∈ Ico Y R with line D m v a, (1:ℝ)/a) - binMass Y R / (D*m)| ≤ 2 / Y := by
  let f (a : ℕ) := (if line D m v a then (1:ℝ) else 0) - 1 / (D*m)
  have hf : ∀ n ≥ Y, |∑ a ∈ Ico Y n, f a| ≤ 2 := by
    intro n hn
    have ha := abs_sub_le ((∑ a ∈ Ico 1 n, if line D m v a then (1:ℝ) else 0) -
      (n:ℝ) / (D*m)) 0 ((∑ a ∈ Ico 1 Y, if line D m v a then (1:ℝ) else 0) -
      (Y:ℝ) / (D*m))
    rw [sub_zero,zero_sub,abs_neg] at ha
    refine le_trans (le_of_eq (congrArg abs ?_))
      (ha.trans ((add_le_add (line_initial hd hm (hy.trans hn) v)
        (line_initial hd hm hy v)).trans (by norm_num)))
    rw [← sum_Ico_consecutive _ hy hn]
    unfold f
    rw [sum_sub_distrib, sum_const,Nat.card_Ico,nsmul_eq_mul, Nat.cast_sub hn]
    ring
  refine le_trans (le_of_eq (congrArg abs ?_)) (abel_limit hy hr f hf)
  rw [binMass,sum_div,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  unfold f
  split <;> ring

end

end Paper
end PierceResidues
