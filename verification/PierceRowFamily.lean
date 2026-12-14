module

public import PierceDigitEnergy

/-!
# Summing a digit contribution over any finite family of input rows
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable (s : ℕ → Finset ι) (f : ι → ∀ m, Row m)

def restrictedFamily (i : ι) (m : ℕ) : Row m :=
  if i ∈ s m then f i m else 0

theorem family_cost (U : Finset ι) (hs : s d ⊆ U) :
    (∑ i ∈ U, powerRow (restrictedFamily s f i d)) = ∑ i ∈ s d, powerRow (f i d) := by
  rw [← sum_subset hs (f := fun i => powerRow (restrictedFamily s f i d)) (fun i _ hi => ?_)]
  · exact sum_congr rfl fun i hi => by rw [restrictedFamily,ite_eq_left hi]
  rw [restrictedFamily,ite_eq_right hi,powerRow_zero]

theorem kick_family (ha : 0 < a) (B : ℕ) :
    (∑ d ∈ Icc 1 B, ∑ i ∈ s (source a d), powerRow (kick a d (f i (source a d)))) ≤
      a * ∑ m ∈ Icc 1 B, ∑ i ∈ s m, powerRow (f i m) := by
  let U := (Icc 1 B).biUnion s
  have sub (m : ℕ) (hp : 0 < m) (hb : m ≤ B) : s m ⊆ U :=
    subset_biUnion_of_mem s (mem_Icc.mpr ⟨hp,hb⟩)
  have hu := sum_le_sum (s := U) (fun i _ => kick_total (restrictedFamily s f i) ha B)
  rw [← mul_sum,sum_comm,sum_comm (t := Icc 1 B)] at hu
  refine le_trans ?_ (hu.trans (le_of_eq (congrArg ((a:ℝ) * ·)
    (sum_congr rfl (fun m hm => family_cost s f U (sub m (mem_Icc.mp hm).1 (mem_Icc.mp hm).2))))))
  refine sum_le_sum fun d hd => ?_
  have hs := sub _ (source_pos a (mem_Icc.mp hd).1) ((source_le ..).trans (mem_Icc.mp hd).2)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => powerRow_nonneg _))
  exact sum_le_sum fun i hi => by rw [restrictedFamily,ite_eq_left hi]

namespace Window

variable (W : Window ξ T) (b : Blocks)

def strike (R a : ℕ) (F : ∀ m, Row m) (d : ℕ) :=
  W.digitScalar b W.plus R a d • kick a d (F (source a d))

theorem strike_bound (R a d : ℕ) (F : ∀ m, Row m) :
    powerRow (W.strike b R a F d) ≤ (1/(R:ℝ))^2 * powerRow (kick a d (F (source a d))) := by
  rw [strike,powerRow_smul]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (powerRow_nonneg _)
  rw [digitScalar,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (b.select_le ..)).trans (W.pulse_le ..)

/-- This estimate uses only the last-digit weight and the norm of the
unrestricted digit. The indexing set may depend on the input conductor. -/
theorem strike_family (R : ℕ) {E : ℝ} (he : 0 ≤ E) (s : ℕ → Finset ι)
    (F : ℕ → ι → ∀ m, Row m)
    (hf : ∀ a ∈ W.useAt R, ∑ m ∈ Icc 1 B, ∑ i ∈ s m, powerRow (F a i m) ≤ E) :
    ∑ a ∈ W.useAt R, ∑ d ∈ Icc 1 B, ∑ i ∈ s (source a d),
      powerRow (W.strike b R a (F a i) d) ≤ E := by
  have hs : W.useAt R ⊆ Icc 1 R := fun _ ha =>
    mem_Icc.mpr ⟨(W.mem_use ha).1,(W.mem_use ha).2.1.le⟩
  refine le_trans (sum_le_card_nsmul _ _ (E / R) ?_) ?_
  · intro a ha
    obtain ⟨hp,hq⟩ := mem_Icc.mp (hs ha)
    have hR : 0 < R := hp.trans hq
    have hl := (kick_family s (F a) hp B).trans (mul_le_mul (Nat.cast_le.mpr hq)
      (hf a ha) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => powerRow_nonneg _) (by positivity))
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hl (sq_nonneg (1/(R:ℝ)))).trans
      (le_of_eq (by field_simp)))
    simp only [mul_sum]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => W.strike_bound b _ _ _ _
  rw [nsmul_eq_mul,mul_comm,div_mul_eq_mul_div]
  rcases Nat.eq_zero_or_pos R with h|h
  · simp [h,he]
  exact (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left (subset_size hs) he)

end Window

end

end Paper
end PierceResidues
