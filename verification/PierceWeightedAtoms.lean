module

public import PierceTheorems

/-!
# Complex atom distances and the weighted comparison in Section 6
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {m : ℕ} {E : ℝ}

/-- The bounded multiplier aligning a complex discrepancy with the real axis. -/
def align (z : ℂ) := (‖z‖:ℂ) / z

theorem align_le (z : ℂ) : ‖align z‖ ≤ 1 := by
  rw [align,norm_div,Complex.norm_of_nonneg (norm_nonneg _)]
  exact div_self_le_one _

theorem align_mul (z : ℂ) : align z * z = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  exact div_mul_cancel₀ _ hz

def weightedAtom (ω : Weight N) (A D m X : ℕ) (r : Record) :=
  discrepancy m X (weighted ω A D (fun a => if a = r then 1 else 0))

theorem weightedAtom_eq (ω : Weight N) (A D m X : ℕ) (r : Record) :
    weightedAtom ω A D m X r =
      (∑ i ∈ full m with record A D (digits m X i) = r, ω (product (digits m X i))) / (m:ℂ) -
      ∑ u ∈ words 1 X with record A D u = r, (mass 1 X u:ℂ) * ω (product u) := by
  simp only [weightedAtom,discrepancy,weighted,LinearMap.coe_mk,AddHom.coe_mk,
    sum_filter,mul_ite,mul_one,mul_zero]

def weightedGap (ω : Weight N) (A D m X : ℕ) :=
  ∑ r ∈ (words 1 X).image (record A D), ‖weightedAtom ω A D m X r‖

theorem weightedAt.sum_bound (h : weightedAt N m A D X E) (ω : Weight N) :
    weightedGap ω A D m X ≤ E := by
  let S := (words 1 X).image (record A D)
  let z := weightedAtom ω A D m X
  let f := fun r : Record => if r ∈ S then align (z r) else 0
  have hf : ∀ a, ‖f a‖ ≤ 1 := by
    intro a
    unfold f
    split
    · exact align_le _
    · simp
  have he : weighted ω A D f =
      ∑ r ∈ S, align (z r) • weighted ω A D (fun a => if a = r then 1 else 0) := by
    funext u
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,weighted,mul_ite,mul_zero,mul_one,sum_ite_eq,f]
    split <;> ring
  have hz := h ω f 1 zero_le_one hf
  rw [he,map_sum,one_mul] at hz
  have e : ∀ r, discrepancy m X
      (align (z r) • weighted ω A D (fun a => if a = r then 1 else 0)) = (‖z r‖:ℂ) :=
    fun r => by rw [map_smul,smul_eq_mul]; exact align_mul _
  simp only [e,← Complex.ofReal_sum,Complex.norm_of_nonneg
    (sum_nonneg (fun _ _ => norm_nonneg _))] at hz
  exact hz

theorem discrepancy_real_part (m X : ℕ) (g : WordTest) :
    (discrepancy m X g).re =
      avg (full m) (fun i => (g (digits m X i)).re) - model 1 X (fun u => (g u).re) := by
  change ((∑ i ∈ full m, g (digits m X i)) / (m:ℂ) -
    ∑ u ∈ words 1 X, (mass 1 X u:ℂ)*g u).re = _
  rw [div_eq_mul_inv,show (m:ℂ)⁻¹ = ↑(m:ℝ)⁻¹ by simp]
  simp only [avg,full_card,model,div_eq_mul_inv,Complex.sub_re,Complex.re_sum,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]

theorem small_weighted (hm : 1 ≤ m) (hx : 2 ≤ X) (h : 16*log (X:ℝ)^2 ≤ log m) :
    weightedAt N m A D X (directCost (log m) (log X)) := by
  intro ω f U hU hf
  let g := weighted ω A D f
  let z := discrepancy m X g
  have hg (u : Finset ℕ) (hu : u ∈ words 1 X) : ‖g u‖ ≤ U := by
    change ‖ω (product u)*f (record A D u)‖ ≤ U
    rw [norm_mul,
      ω.unit _ (product_pos (mem_words.mp hu)),one_mul]
    exact hf _
  let q : WordTest := ((align z)/U) • g
  have hq (u : Finset ℕ) (hu : u ∈ words 1 X) : |(q u).re| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    change ‖align z / U * g u‖ ≤ 1
    rw [norm_mul,norm_div,
      Complex.norm_of_nonneg hU,div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) (align_le _)).trans (hg _ hu))
      hU).trans (div_self_le_one _)
  by_cases hp : 0 < U
  · have b := direct hm hx h (fun i => (q (digits m X i)).re) (fun u => (q u).re)
      (fun i hi => hq _ (mem_words.mpr (digits_subset (by omega) (mem_Icc.mp hi).2)))
      hq (fun _ _ _ => rfl)
    rw [← discrepancy_real_part] at b
    have he : discrepancy m X q = ↑(‖z‖ / U) := by
      unfold q
      rw [map_smul,smul_eq_mul,
        div_mul_eq_mul_div,Complex.ofReal_div]
      exact congrArg (· / (U:ℂ)) (align_mul z)
    rw [he,Complex.ofReal_re,abs_of_nonneg (by positivity),div_le_iff₀ hp,mul_comm] at b
    exact b
  have h0 : U = 0 := le_antisymm (le_of_not_gt hp) hU
  have hf0 : f = 0 := funext fun a => norm_le_zero_iff.mp ((hf a).trans h0.le)
  simp [hf0,h0,show weighted ω A D 0 = 0 by funext u; simp [weighted]]

end

end Paper
end PierceResidues
