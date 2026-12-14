module

public import PierceGates

/-!
# Word weights and operators restricted by a denominator test
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

def colour (q : ℕ → ℂ) (ω : Weight N) (A C : ℕ) (u : Finset ℕ) :=
  (∏ a ∈ u, q a) * wordCoeff ω A C u

theorem weight_one (ω : Weight N) : ω 1 = 1 := by
  have h : ω 1 ≠ 0 := norm_pos_iff.mp (by rw [ω.unit 1 (by decide)]; exact zero_lt_one)
  exact mul_left_cancel₀ h (by simpa using (ω.mul 1 1 (by decide) (by decide)).symm)

theorem colour_empty (q : ℕ → ℂ) (ω : Weight N) (A C : ℕ) :
    colour q ω A C ∅ = (A:ℂ) / C := by
  simp [colour,wordCoeff,mass,product,weight_one]

theorem colour_one (q : ℕ → ℂ) (ω : Weight N) (A C a : ℕ) :
    colour q ω A C {a} = q a * (A / (a * (C:ℂ))) * ω a := by
  simp [colour,wordCoeff,mass,product,mul_assoc,mul_comm]

theorem colour_abs {q : ℕ → ℂ} (hq : ∀ a, ‖q a‖ ≤ 1) (ω : Weight N)
    (ha : 0 < A) (hu : u ∈ words A C) :
    ‖colour q ω A C u‖ ≤ mass A C u := by
  rw [colour,wordCoeff,norm_mul,norm_mul,ω.unit _ (product_pos (words_sub ha hu)),mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg ..),norm_prod]
  exact mul_le_of_le_one_left (mass_nonneg ..)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => hq a)

theorem colour_joint (q : ℕ → ℂ) (ω : Weight N) (ha : 0 < A) (hy : A ≤ Y)
    (hu : u ∈ words A Y) (hv : v ∈ words Y C) :
    colour q ω A C (u ∪ v) = colour q ω A Y u * colour q ω Y C v := by
  have hd := adjacent_disjoint hu hv
  unfold colour wordCoeff
  rw [prod_union hd,mass_mul ha hy hu hv,product_union hd,
    ω.mul _ _ (product_pos (words_sub ha hu)) (product_pos (words_sub (ha.trans_le hy) hv)),
    Complex.ofReal_mul]
  ring

def batch (n B : ℕ) (q : ℕ → ℂ) (ω : Weight N) (A C : ℕ) (P : Gate) :=
  ∑ u ∈ words A C, colour q ω A C u • ship n B u (fun m => P m u)

def atCount (P : Gate) (j : ℕ) : Gate := fun m u => u.card = j ∧ P m u

theorem batch_formula (f : Bundle n B) (q : ℕ → ℂ) (ω : Weight N) (A C : ℕ) (P : Gate) :
    batch n B q ω A C P f =
      ∑ u ∈ words A C, colour q ω A C u • ship n B u (fun m => P m u) f := by
  rw [batch,LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

theorem batch_joint (f : Bundle n B) (q : ℕ → ℂ) (ω : Weight N)
    (ha : 0 < A) (hy : A ≤ Y) (hc : Y ≤ C) (P S : Gate) :
    batch n B q ω Y C S (batch n B q ω A Y P f) =
      batch n B q ω A C (combineTests Y P S) f := by
  rw [batch_formula, batch_formula, batch_formula,split_sum hy hc,sum_comm (s := words A Y)]
  refine sum_congr rfl fun v hv => ?_
  rw [map_sum,smul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [map_smul,smul_smul,mul_comm,colour_joint q ω ha hy hu hv,ship_join hu hv]
  exact congrArg (_ • ·) (ship_congr _ (fun m _ _ => (separate_tests hu hv P S m).symm) f)

theorem batch_congr (f : Bundle n B) (q : ℕ → ℂ) (ω : Weight N) {P S : Gate}
    (he : ∀ m, 0 < m → m ∣ n → ∀ u ∈ words A C, P m u ↔ S m u) :
    batch n B q ω A C P f = batch n B q ω A C S f := by
  rw [batch_formula,batch_formula]
  exact sum_congr rfl fun u hu =>
    congrArg (_ • ·) (ship_congr _ (fun m hm hd => he m hm hd u hu) f)

theorem ship_false (f : Bundle n B) (P : ℕ → Prop) (h : ∀ m, ¬P m) (u : Finset ℕ) :
    ship n B u P f = 0 := by
  rw [← pin_decomp f,map_sum]
  exact sum_eq_zero fun r _ => by rw [ship_pin,ite_eq_right (h _)]

theorem batch_filter (f : Bundle n B) (q : ℕ → ℂ) (ω : Weight N) (A C : ℕ) (P : Gate)
    (p : Finset ℕ → Prop) [DecidablePred p] :
    batch n B q ω A C (fun m u => p u ∧ P m u) f =
      ∑ u ∈ words A C with p u, colour q ω A C u • ship n B u (fun m => P m u) f := by
  rw [batch_formula,sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : p u
  · simp only [h,true_and,ite_true]
  · rw [ship_false _ _ (fun _ hh => h hh.1),smul_zero,ite_eq_right h]


end

end Paper
end PierceResidues
