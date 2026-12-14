module

public import PierceOrdinary

/-!
# Exponential moments for additive costs on consecutive words
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


abbrev Toll := ℕ → Finset ℕ → ℝ

def joinToll (Y : ℕ) (F G : Toll) : Toll := fun m u =>
  F m (u.filter (· < Y)) + G (after m (u.filter (· < Y))) (u.filter (fun a => ¬a < Y))

theorem join_value (F G : Toll) (n : ℕ) (hu : u ∈ words A Y) (hv : v ∈ words Y C) :
    joinToll Y F G n (u ∪ v) = F n u + G (after n u) v := by
  obtain ⟨hl,hr⟩ := split_filters hu hv
  rw [joinToll,hl,hr]

def expense (z : ℝ) (n A C : ℕ) (F : Toll) :=
  ∑ u ∈ words A C, mass A C u * exp (z * F n u)

theorem expense_joint {z p q : ℝ} {F G H : Toll}
    (ha : 0 < A) (hy : A ≤ Y) (hc : Y ≤ C)
    (he : ∀ u ∈ words A Y, ∀ v ∈ words Y C, H n (u ∪ v) = F n u + G (after n u) v)
    (hf : expense z n A Y F ≤ exp p) (hg : ∀ u ∈ words A Y,
      expense z (after n u) Y C G ≤ exp q) :
    expense z n A C H ≤ exp (p+q) := by
  rw [exp_add,expense,split_sum hy hc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hf (exp_pos _).le)
  rw [expense,sum_mul]
  refine sum_le_sum fun u hu => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hg u hu)
    (mul_nonneg (mass_nonneg ..) (exp_pos _).le))
  rw [expense,mul_sum]
  exact sum_le_sum fun v hv => by rw [he _ hu _ hv,mass_mul ha hy hu hv,mul_add,exp_add]; exact le_of_eq (by ring)

theorem expense_tail {z p E : ℝ} {F : Toll} (hz : 0 < z) (h : expense z n A C F ≤ exp p) :
    prob A C (fun u => ¬ F n u ≤ E) ≤ exp (p-z*E) := by
  rw [prob_eq,exp_sub,le_div_iff₀ (exp_pos _),sum_mul]
  refine le_trans ?_ h
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun u => mass A C u * exp (z*F n u))
    (filter_subset (fun u => ¬ F n u ≤ E) (words A C)) (fun _ _ _ => mul_nonneg (mass_nonneg ..) (exp_pos _).le))
  exact sum_le_sum fun _ hu => mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (not_le.mp (mem_filter.mp hu).2).le hz.le)) (mass_nonneg ..)

namespace Tiling

variable (P : Tiling D ξ T A C)

def toll : Toll := fun n u => T * (P.score n u:ℝ)

theorem toll_pos (h : 0 < T) (n : ℕ) (u : Finset ℕ) : 0 ≤ P.toll n u :=
  mul_nonneg h.le (Nat.cast_nonneg _)

theorem toll_joint (P : Tiling D ξ T A Y) (U : Tiling D ξ T Y C)
    (hn : 0 < n) (hu : u ∈ words A Y) (hv : v ∈ words Y C) :
    (P.glue U).toll n (u ∪ v) = P.toll n u + U.toll (after n u) v := by
  simp only [toll,score_joint P U hn hu hv,Nat.cast_add,mul_add]

theorem toll_single (J : Slot ξ T) (hc hh) (hd : n ∣ N) :
    expense (nu ξ) n J.Y J.R (singleton D J hc hh).toll ≤
      exp (J.rareWeight N (growth T (nu ξ))) := by
  refine le_trans ?_ (add_one_le_exp _)
  rw [← Paper.mass_sum J.pos J.order.le,Slot.rareWeight,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun u hu => ?_
  rw [toll,score_single _ _ _ _ hu]
  by_cases h : ordinary ξ T n u
  · rw [ite_eq_left h,Nat.cast_zero,mul_zero,mul_zero,exp_zero,mul_one]
    exact le_add_of_nonneg_left (ite_nonneg (mul_nonneg (mass_nonneg ..)
      (pow_nonneg (growth_pos ..).le _)) le_rfl)
  rw [ite_eq_right h,ite_eq_left (ordinary_rare J hd hu h),growth_pow,growth]
  refine le_trans ?_ (le_add_of_nonneg_right (mass_nonneg ..))
  exact le_of_eq (by ring_nf)

theorem toll_expense (hn : 0 < n) (hd : n ∣ N) :
    expense (nu ξ) n A C P.toll ≤ exp (∑ J ∈ P.bins, J.rareWeight N (growth T (nu ξ))) := by
  revert n
  apply P.bins_induction (fun a U => ∀ {n : ℕ}, 0 < n → n ∣ N →
    expense (nu ξ) n a C U.toll ≤ exp (∑ J ∈ U.bins, J.rareWeight N (growth T (nu ξ))))
  · intro U he n _ _
    simp only [expense,toll,score,he,sum_empty,Nat.cast_zero,mul_zero,exp_zero,mul_one]
    exact (Paper.mass_sum U.pos U.order).le
  intro J hc hh U ih n hn hd
  let V := singleton D J hc hh
  change expense _ _ _ _ (V.glue U).toll ≤ exp (∑ J ∈ V.bins ∪ U.bins, _)
  rw [sum_union (V.apart U),show V.bins = {J} from rfl,sum_singleton]
  exact expense_joint V.pos V.order U.order (fun _ hu _ hv => V.toll_joint U hn hu hv)
    (toll_single J hc hh hd) (fun u _ => ih (after_pos hn u) ((after_dvd n u).trans hd))

end Tiling


end

end Paper
end PierceResidues
