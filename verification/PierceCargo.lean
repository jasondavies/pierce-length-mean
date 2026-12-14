module

public import PierceTolls

/-!
# The support and norm cost of a specified exceptional word
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


variable {f : Bundle n B} {q : ℕ → ℂ} {P : Gate}

def Carried (Q : ℕ) (f : Bundle n B) := ∀ r, Supports (residual r) Q (f r)

theorem Carried.up (h : Carried Q f) (hl : Q ≤ R) : Carried R f :=
  fun r => (h r).mono hl

theorem Carried.delivery (h : Carried Q f) (hp : 0 < product u) (G : ℕ → Prop) :
    Carried (Q*product u) (Paper.ship n B u G f) := by
  intro t
  rw [← pin_decomp f,map_sum,Finset.sum_apply]
  refine supports_sum _ _ fun r _ => ?_
  rw [ship_pin]
  split
  · unfold pin
    split
    · next e =>
      rw [← e,landed_den]
      exact (h r).word (residual_pos r) hp
    · exact supports_zero _ _ _
  · exact supports_zero _ _ _

theorem Carried.group (h : Carried Q f) (ha : 0 < A) (hle : C ≤ R)
    (q : ℕ → ℂ) (ω : Weight N) (P : Gate) (j : ℕ) :
    Carried (Q*R^j) (Paper.batch n B q ω A C (atCount P j) f) := by
  intro t
  unfold atCount
  rw [batch_filter,Finset.sum_apply]
  refine supports_sum _ _ fun u hu => ?_
  obtain ⟨hu,hj⟩ := mem_filter.mp hu
  have he := words_sub ha hu
  have hl : product u ≤ R^j := by
    rw [← hj]
    exact (product_le he).trans (Nat.pow_le_pow_left hle _)
  exact ((h.delivery (product_pos he) (fun m => P m u)).up (Nat.mul_le_mul_left _ hl) t).smul _

theorem Carried.price (h : Carried Q f) (hp : 0 < product u)
    (hb : Q*product u ≤ B) (G : ℕ → Prop) :
    volume (ship n B u G f) ≤ √(product u) * volume f := by
  conv_lhs => rw [← pin_decomp f,map_sum]
  conv_rhs => rw [volume,mul_sum]
  refine (volume_sum _ _).trans (sum_le_sum fun r _ => ?_)
  rw [ship_pin]
  split
  · rw [volume_pin,← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,sq_sqrt (by positivity),mul_comm]
    rw [← word_norm_sq (h r) (residual_pos r) hp hb]
    exact le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast gain_pos (residual_pos r) u)
  · simp only [volume,Pi.zero_apply,norm_zero,sum_const_zero]
    positivity

theorem Carried.quoted (h : Carried Q f) (ha : 0 < A) (ht : log C ≤ T)
    (hb : Q*C^j ≤ B) (hq : ∀ a, ‖q a‖ ≤ 1) (ω : Weight N)
    (P : Gate) (hj : 0 < j) :
    volume (batch n B q ω A C (atCount P j) f) ≤
      binMass A C * (exp ((j:ℝ)*T/2) * volume f) := by
  let S := (words A C).filter (fun u => u.card = j)
  have he (u : Finset ℕ) (hu : u ∈ S) :
      volume (colour q ω A C u • ship n B u (fun m => P m u) f) ≤
        mass A C u * (exp ((j:ℝ)*T/2) * volume f) := by
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    have hs := words_sub ha hu
    have hp := product_pos hs
    have hl := product_le hs
    rw [he] at hl
    have hn : √(product u) ≤ exp ((j:ℝ)*T/2) := by
      rw [← log_le_iff_le_exp (by positivity),log_sqrt (by positivity)]
      have h1 := log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hl)
      rw [Nat.cast_pow,log_pow] at h1
      exact div_le_div_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left ht
        (Nat.cast_nonneg _))) (by norm_num)
    rw [volume_smul]
    exact mul_le_mul (colour_abs hq ω ha hu) ((h.price hp
      ((Nat.mul_le_mul_left Q hl).trans hb) _).trans
        (mul_le_mul_of_nonneg_right hn (volume_pos f))) (volume_pos _) (mass_nonneg ..)
  unfold atCount
  rw [batch_filter]
  refine (volume_sum _ _).trans ((sum_le_sum he).trans ?_)
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (exp_pos _).le (volume_pos f))
  by_cases hac : A ≤ C
  · have h0 : ∅ ∈ words A C := mem_words.mpr (empty_subset _)
    have h1 := sum_erase_add _ (mass A C) h0
    rw [mass_sum ha hac] at h1
    refine le_trans (sum_le_sum_of_subset_of_nonneg (s := S) (t := (words A C).erase ∅)
      (fun u hu => mem_erase.mpr ⟨(card_pos.mp (show 0 < u.card by rw [(mem_filter.mp hu).2]; exact hj)).ne_empty,
        (mem_filter.mp hu).1⟩) (fun _ _ _ => mass_nonneg ..)) ?_
    have h2 : mass A C ∅ = A / (C:ℝ) := by simp [mass,product]
    have h3 : 1 - (A:ℝ)/C ≤ binMass A C := by
      have hc := ha.trans_le hac
      have he : (↑(C-A):ℝ)*(1/(C:ℝ)) ≤ binMass A C := by
        rw [← Nat.card_Ico A C,← nsmul_eq_mul,← sum_const]
        exact sum_le_sum fun _ h => one_div_le_one_div_of_le
          (Nat.cast_pos.mpr (ha.trans_le (mem_Ico.mp h).1))
          (Nat.cast_le.mpr (mem_Ico.mp h).2.le)
      rw [Nat.cast_sub hac,← mul_div_assoc,mul_one,sub_div,div_self (by positivity)] at he
      exact he
    linarith
  have hs : S = ∅ := by simp [S,words,Ico_eq_empty_of_le (not_le.mp hac).le,hj.ne]
  rw [hs,sum_empty]
  exact sum_nonneg fun _ _ => by positivity


end

end Paper
end PierceResidues
