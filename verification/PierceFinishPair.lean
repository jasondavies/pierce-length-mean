module

public import PierceJunction

/-!
# Recovering the two local residue estimates from measured word tests
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {i l k : ℕ} {P S : Gate} {δ E t : ℝ}

theorem combine_loss (hn : 0 < n) (ha : 0 < A) (hy : A ≤ Y) (hc : Y ≤ C)
    (hp : prob A Y (fun u => ¬P n u) ≤ δ)
    (hs : ∀ m, 0 < m → m ∣ n → prob Y C (fun u => ¬S m u) ≤ E) :
    prob A C (fun u => ¬combineTests Y P S n u) ≤ δ + E := by
  rw [prob_indicator,split_sum hy hc]
  refine le_trans ?_ (add_le_add hp (le_refl E))
  conv_rhs =>
    rw [prob_indicator,← one_mul E,← mass_sum ha hy,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun u hu => ?_
  have h := hs _ (after_pos hn u) (after_dvd n u)
  rw [prob_indicator] at h
  by_cases h1 : P n u
  · rw [ite_eq_right (not_not.mpr h1),zero_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (mass_nonneg ..))
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    simp only [separate_tests hu hv,h1,true_and,mass_mul ha hy hu hv,mul_ite,mul_zero,le_refl]
  have he : 0 ≤ E := le_trans (sum_nonneg fun _ _ => ite_nonneg (mass_nonneg ..) le_rfl) h
  rw [ite_eq_left h1]
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (mass_nonneg ..) he))
  conv_rhs => rw [← mul_one (mass A Y u),← mass_sum (ha.trans_le hy) hc,mul_sum]
  refine sum_le_sum fun v hv => ?_
  simp [separate_tests hu hv,h1,mass_mul ha hy hu hv]

theorem finish_pair (hd : Spacious D) (hn : 0 < n) (hb : 1 ≤ B)
    (hy : l ≤ i) (hc : i ≤ j)
    (hp : ∀ u ∈ words (D^l) (D^j), allowed (D^l) (D^i) (D^j) u → product u ≤ B)
    (loss : prob (D^l) (D^j) (fun u => ¬combineTests (D^i) P S n u) ≤ δ)
    (h : GroupEstimate N D n (D^l) (D^i) (D^j) B P S (exp t))
    (he : exp (0.00005*width (D^l) (D^j) + t) ≤ E) :
    residuePair N D n (D^l) (D^i) (D^j) δ E := by
  refine ⟨acceptedSet _ _ n (combineTests (D^i) P S),filter_subset ..,?_,fun ω => ?_⟩
  · rwa [rejected_eq]
  rw [exp_add] at he
  exact (h.bound hd hn hb hy hc hp ω (exp_pos _).le).trans he

theorem allowed_product (ha : 0 < A) (hc : 0 < C)
    (hu : u ∈ words A C) (h : allowed A Y C u) : product u ≤ C^⌊1.30*width A C⌋₊ :=
  (product_le (words_sub ha hu)).trans (Nat.pow_le_pow_right hc (Nat.le_floor h.1))

theorem decay_geometric {w : ℝ} (h : 0.75*w ≤ (j:ℝ)) :
    (3/4:ℝ)^j ≤ exp (-0.21*w) := by
  rw [← log_le_iff_le_exp (by positivity),log_pow,show (3/4:ℝ) = 0.75 by norm_num]
  linarith [mul_le_mul_of_nonneg_left log_three_quarters.2 (Nat.cast_nonneg (α := ℝ) j)]

def spaceSize (A C : ℕ) := C^⌊1.30*width A C⌋₊

theorem space_pos (A : ℕ) (hc : 0 < C) : 1 ≤ spaceSize A C := Nat.one_le_pow _ _ hc

theorem space_bound (A : ℕ) (ht : log C ≤ T) (h : 2 ≤ T) :
    log (spaceSize A C) ≤ T^50 := by
  have h1 : (↑⌊1.30*width A C⌋₊:ℝ) ≤ 1.30*T :=
    (Nat.cast_le.mpr (Nat.floor_mono (show 1.30*width A C ≤ 1.30*T from by
      unfold width; linarith [log_natCast_nonneg A]))).trans (Nat.floor_le (by linarith))
  rw [spaceSize,level_eq,level]
  refine (mul_le_mul h1 ht (log_natCast_nonneg _) (by linarith)).trans ?_
  refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ T) (by decide : 3 ≤ 50))
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg T)]

theorem countsOK.count {T : ℝ} (h : countsOK A Y C k j)
    (ht : log C ≤ T) (hl : 2 ≤ T) : (↑(k+j:ℕ):ℝ) ≤ T^20 := by
  refine h.1.trans (le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ T)
    (by decide : 2 ≤ 20)))
  unfold width
  nlinarith [log_natCast_nonneg A]


end

end Paper
end PierceResidues
