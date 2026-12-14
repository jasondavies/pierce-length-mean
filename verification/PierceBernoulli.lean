module

public import PierceCharacteristic

/-!
# Replacing the independent characteristic function by an exponential
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


variable {y t : ℝ}

theorem contract_product (s : Finset ι) (f g : ι → ℂ) (e : ι → ℝ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (he : ∀ i ∈ s, ‖f i - g i‖ ≤ e i) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, e i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h := ih (fun _ h => hf _ (mem_insert_of_mem h)) (fun _ h => hg _ (mem_insert_of_mem h))
      (fun _ h => he _ (mem_insert_of_mem h))
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    rw [show f i*(∏ x ∈ s, f x) - g i*(∏ x ∈ s, g x) =
      (f i-g i)*(∏ x ∈ s, f x) + g i*((∏ x ∈ s, f x) - ∏ x ∈ s, g x) by ring]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · rw [norm_mul,norm_prod]
      exact (mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun _ h => hf _ (mem_insert_of_mem h)))).trans (he _ (mem_insert_self ..))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg _ (mem_insert_self ..))).trans h

def changeTerm (y : ℝ) (a : ℕ) := (cisReal y-1)/((a:ℂ)+1)

theorem change_size (y : ℝ) (a : ℕ) :
    ‖changeTerm y a‖ = ‖cisReal y-1‖ / (a+1:ℝ) := by
  rw [changeTerm,norm_div]
  have e : (a:ℂ)+1 = ↑((a:ℝ)+1) := by push_cast; rfl
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem cis_small (hy : |y| ≤ 1) : ‖cisReal y-1‖ ≤ 2*|y| := by
  have h : ‖(y:ℂ)*Complex.I‖ = |y| := by simp
  rw [← h]
  exact Complex.norm_exp_sub_one_le (h.le.trans hy)

theorem change_contract (y : ℝ) (a : ℕ) : ‖1+changeTerm y a‖ ≤ 1 := by
  have he : 1+changeTerm y a = ((a:ℂ)+cisReal y)/((a:ℂ)+1) := by
    have h : (a:ℂ)+1 ≠ 0 := by exact_mod_cast (show a+1 ≠ 0 by omega)
    unfold changeTerm
    field_simp
    ring
  have hp : (a:ℂ)+1 = ↑((a:ℝ)+1) := by push_cast; rfl
  rw [he,norm_div,hp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    div_le_iff₀ (by positivity),one_mul]
  simpa [cisReal_norm] using norm_add_le (a:ℂ) (cisReal y)

theorem change_exp_contract (y : ℝ) (a : ℕ) : ‖Complex.exp (changeTerm y a)‖ ≤ 1 := by
  rw [Complex.norm_exp,exp_le_one_iff]
  have h := (Complex.re_le_norm _).trans (change_contract y a)
  rw [Complex.add_re,Complex.one_re] at h
  linarith

theorem change_error (hy : |y| ≤ 1) (ha : 1 ≤ a) :
    ‖(1+changeTerm y a)-Complex.exp (changeTerm y a)‖ ≤ 4*y^2 * (1/(a:ℝ)^2) := by
  have h1 : ‖changeTerm y a‖ ≤ 1 := by
    rw [change_size,div_le_iff₀ (by positivity)]
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
    linarith [cis_small hy]
  rw [norm_sub_rev,← sub_sub]
  refine (Complex.norm_exp_sub_one_sub_id_le h1).trans ?_
  have hl : ‖changeTerm y a‖ ≤ 2*|y|/(a:ℝ) := by
    rw [change_size]
    exact div_le_div₀ (by positivity) (cis_small hy) (by positivity) (by linarith)
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) hl 2) (le_of_eq ?_)
  rw [div_pow,mul_pow,sq_abs]
  ring

def countExponent (X : ℕ) (y : ℝ) :=
  (↑(-(log X)*y):ℂ)*Complex.I + (mu 1 X:ℂ)*(cisReal y-1)

theorem poisson_bound (hx : 1 ≤ X) (h : |angle X t| ≤ 1) :
    ‖modelChar X t - Complex.exp (countExponent X (angle X t))‖ ≤ 8 * (angle X t)^2 := by
  let y := angle X t
  have he : (mu 1 X:ℂ)*(cisReal y-1) = ∑ a ∈ Ico 1 X, changeTerm y a := by
    rw [mu,Complex.ofReal_sum,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    unfold changeTerm
    push_cast
    ring
  rw [model_formula hx,countExponent,Complex.exp_add,he,Complex.exp_sum]
  change ‖cisReal _ * _ - cisReal _ * _‖ ≤ _
  rw [← mul_sub,norm_mul,cisReal_norm,one_mul]
  refine (contract_product _ (fun a => 1+changeTerm y a) (fun a => Complex.exp (changeTerm y a))
    (fun a => 4*y^2*(1/(a:ℝ)^2)) (fun a _ => change_contract y a)
    (fun a _ => change_exp_contract y a) (fun _ ha => change_error h (mem_Ico.mp ha).1)).trans ?_
  have hs : Ico 1 X ⊆ Icc 1 X := fun a ha => mem_Icc.mpr ⟨(mem_Ico.mp ha).1,(mem_Ico.mp ha).2.le⟩
  rw [← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans (inverse_square_tail le_rfl X))
    (by positivity : 0 ≤ 4*y^2)) ?_
  simp only [Nat.cast_one,div_one,y]
  exact le_of_eq (by ring)


end

end Paper
end PierceResidues
