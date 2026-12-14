module

public import PierceTailScales

/-!
# The independent word law escapes the support of any N words
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


variable {s : Finset (Finset ℕ)} {x : ℝ}

def upperDigits (Y X : ℕ) (u : Finset ℕ) := u ∩ Ico Y X

theorem upper_product (hu : u ∈ words 1 X) (hy : 1 ≤ Y) :
    (↑(upperDigits Y X u).card:ℝ) * log Y ≤ log (product u : ℝ) := by
  have hs : upperDigits Y X u ⊆ u := inter_subset_left
  have he : Y^(upperDigits Y X u).card ≤ product u := by
    rw [← prod_const]
    refine le_trans (prod_le_prod (s := upperDigits Y X u) (f := fun _ => Y)
      (g := id) (fun _ h => (mem_Ico.mp (mem_inter.mp h).2).1)) ?_
    exact prod_le_prod_of_subset_of_one_le hs (fun a h _ => (mem_Ico.mp (mem_words.mp hu h)).1)
  rw [← log_pow,← Nat.cast_pow]
  exact log_le_log (by positivity) (Nat.cast_le.mpr he)

theorem upper_digits_loss (hx : 100 ≤ log X) :
    ∃ Y : ℕ, log X / 2 ≤ log Y ∧ 1 ≤ Y ∧ Y ≤ X ∧
      prob 1 X (fun u => (↑(upperDigits Y X u).card:ℝ) < log X/5) ≤ exp (-0.01*log X) := by
  have hp : 0 < X := by
    by_contra! e
    norm_num [Nat.eq_zero_of_le_zero e] at hx
  obtain ⟨hy,h1,h2⟩ := round_cut (by linarith : 0 < log X / 2)
  let Y := ⌈exp (log X / 2)⌉₊
  have hY : 1 ≤ Y := Nat.le_trans (by decide : 1 ≤ 2) hy
  have hX : Y ≤ X := Nat.cast_le.mp
    ((log_le_log_iff (by positivity : 0 < (Y:ℝ)) (by positivity : 0 < (X:ℝ))).mp (by linarith))
  refine ⟨Y,h1,hY,hX,?_⟩
  unfold upperDigits
  rw [prob_right le_rfl hY hX (fun u => (u.card:ℝ) < log X/5)]
  have hw : 0.4*log X ≤ width Y X := by unfold width; linarith
  refine le_trans (prob_mono (q := fun u => (u.card:ℝ) < 0.75*(0.4*log X))
    (fun _ _ h => by linarith)) ?_
  refine (lower_loss hY hX hw (by linarith)).trans (exp_le_exp.mpr ?_)
  linarith

theorem tiny_word (hx : 100 ≤ log X) (hu : u ∈ words 1 X)
    (hy : 1 ≤ Y) (hY : log X/2 ≤ log Y) (h : log X/5 ≤ (↑(upperDigits Y X u).card:ℝ)) :
    mass 1 X u ≤ exp (-0.1*(log X)^2) := by
  have hp := product_pos (mem_words.mp hu)
  have hh : 0.1*(log X)^2 ≤ log (product u:ℝ) := by
    refine le_trans ?_ (upper_product hu hy)
    nlinarith [mul_le_mul h hY (by linarith) (Nat.cast_nonneg _)]
  rw [mass,Nat.cast_one,neg_mul,exp_neg]
  exact (one_div_le_one_div_of_le (exp_pos _) (((le_log_iff_exp_le (Nat.cast_pos.mpr hp)).mp hh).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by
      have he : X ≠ 0 := by intro h'; norm_num [h'] at hx
      exact_mod_cast (show 1 ≤ X by omega))))).trans (one_div _).le

theorem sparse_words (hx : 100 ≤ log X) (hs : s.card ≤ N) :
    prob 1 X (· ∈ s) ≤ exp (-0.01*log X) + N*exp (-0.1*(log X)^2) := by
  obtain ⟨Y,hY,hy,_,hh⟩ := upper_digits_loss hx
  let p (u : Finset ℕ) := (↑(upperDigits Y X u).card:ℝ) < log X/5
  let q (u : Finset ℕ) := u ∈ s ∧ ¬p u
  refine le_trans (prob_mono (q := fun u => p u ∨ q u) (fun u _ h =>
    or_iff_not_imp_left.mpr (fun h' => ⟨h,h'⟩))) ((prob_union ..).trans (add_le_add hh ?_))
  rw [prob_eq]
  have he : (words 1 X).filter q ⊆ s := fun _ h => (mem_filter.mp h).2.1
  refine le_trans (sum_le_sum (fun u hu => tiny_word hx (mem_filter.mp hu).1 hy hY
    (not_lt.mp (mem_filter.mp hu).2.2))) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card he).trans hs)) (exp_pos _).le


end

end Paper
end PierceResidues
