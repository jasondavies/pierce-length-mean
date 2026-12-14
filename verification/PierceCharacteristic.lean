module

public import PierceSimultaneous

/-!
# Characteristic functions of the centered and normalized counts
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


variable {s : Finset ℕ} {E t : ℝ} {H : ℕ → Finset ℕ → ℝ}

def normalCount (X : ℕ) (j : ℕ) := ((j:ℝ) - log X) / √(log X)

def cisReal (y : ℝ) := Complex.exp ((y:ℂ)*Complex.I)

theorem cisReal_norm (y : ℝ) : ‖cisReal y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

def sampleCount (t : ℝ) (X j : ℕ) := cisReal (t * normalCount X j)

def gridChar (N X : ℕ) (s : Finset ℕ) (t : ℝ) :=
  ∑ m ∈ s, (↑(1/(s.card:ℝ)):ℂ) * sampleCount t X (digits N X m).card

def modelChar (X : ℕ) (t : ℝ) :=
  ∑ u ∈ words 1 X, (mass 1 X u:ℂ) * sampleCount t X u.card

theorem GridCoupling.char_bound (h : GridCoupling N X s H) (hx : 1 ≤ X)
    (he : eventMass s (words 1 X) H (mismatch N D X) ≤ E) (t : ℝ) :
    ‖gridChar N X s t - modelChar X t‖ ≤ 2 * E := by
  let f m := sampleCount t X (digits N X m).card
  let g (u : Finset ℕ) := sampleCount t X u.card
  have h1 : gridChar N X s t =
      ∑ m ∈ s, ∑ u ∈ words 1 X, (H m u:ℂ)*f m := by
    refine sum_congr rfl fun m hm => ?_
    rw [← sum_mul,← Complex.ofReal_sum,h.2.rows _ hm]
  have h2 : modelChar X t =
      ∑ m ∈ s, ∑ u ∈ words 1 X, (H m u:ℂ)*g u := by
    rw [sum_comm (s := s)]
    refine sum_congr rfl fun u hu => ?_
    rw [← sum_mul,← Complex.ofReal_sum,h.2.columns _ hu]
  rw [h1,h2,← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
  rw [eventMass,mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun m hm => ?_)
  rw [← sum_sub_distrib,sum_filter,mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun u hu => ?_)
  have hh := h.2.nonneg m hm u hu
  by_cases hg : mismatch N D X m u
  · rw [ite_eq_left hg,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh,
      mul_comm (2:ℝ)]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans ?_) hh
    unfold f g sampleCount
    rw [cisReal_norm,cisReal_norm]
    norm_num
  have hw := mem_words.mpr (digits_subset hx (mem_Icc.mp (h.1.sub hm)).2)
  have hd : hist D (digits N X m) = hist D u := congrArg Prod.fst
    (show record N D (digits N X m) = record N D u from not_not.mp hg)
  have hc : (digits N X m).card = u.card := by
    rw [← hist_total hw D,← hist_total hu D,hd]
  simp only [f,g,hc,sub_self,norm_zero,ite_eq_right hg,mul_zero,le_refl]

theorem complex_generating (hx : 1 ≤ X) (z : ℂ) :
    ∑ u ∈ words 1 X, (mass 1 X u:ℂ) * z ^ u.card =
    ∏ a ∈ Ico 1 X, (1 + (z-1) / ((a:ℂ)+1)) := by
  calc
    _ = (1:ℂ) / X * ∏ a ∈ Ico 1 X, (1 + z / a) := by
      rw [prod_one_add,mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [prod_div_distrib,prod_const,mass,product]
      push_cast
      ring
    _ = (1:ℂ) / X * ∏ a ∈ Ico 1 X,
        (((a:ℂ)+1)/a * (1 + (z-1)/((a:ℂ)+1))) := by
      congr 1
      refine prod_congr rfl fun a ha => ?_
      have h : 1 ≤ a := (mem_Ico.mp ha).1
      have hp : (a:ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
      have ht : (a:ℂ)+1 ≠ 0 := by exact_mod_cast (show a+1 ≠ 0 by omega)
      field_simp
      ring
    _ = _ := by
      have he := congrArg Complex.ofReal (telescope (A := 1) le_rfl hx)
      push_cast at he
      rw [prod_mul_distrib,he,← mul_assoc]
      have hp : (X:ℂ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
      field_simp

def angle (X : ℕ) (t : ℝ) := t / √(log X)

theorem sampleCount_expand (t : ℝ) (X j : ℕ) :
    sampleCount t X j = cisReal (-(log X)*angle X t) * cisReal (angle X t)^j := by
  unfold sampleCount cisReal normalCount angle
  rw [← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem model_formula (hx : 1 ≤ X) (t : ℝ) :
    modelChar X t = cisReal (-(log X)*angle X t) *
      ∏ a ∈ Ico 1 X, (1 + (cisReal (angle X t)-1)/((a:ℂ)+1)) := by
  rw [← complex_generating hx,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [sampleCount_expand,mul_left_comm]


end

end Paper
end PierceResidues
