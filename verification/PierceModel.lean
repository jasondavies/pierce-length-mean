module

public import PierceMatrix

/-!
# The ideal matrix on the full Fourier space
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N d m g h X B : ℕ} {T ξ : ℝ} {f : Space B}

theorem sum_reverse {M : Type*} [AddCommMonoid M] (hd : 0 < d) (F : ℕ → M) :
    ∑ g ∈ d.divisors, F (d/g) = ∑ m ∈ d.divisors, F m := by
  have h1 : ∀ i ∈ d.divisors, d/i ∈ d.divisors := fun i hi =>
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hi),hd.ne'⟩
  have h2 := fun i (hi : i ∈ d.divisors) => Nat.div_div_self (Nat.dvd_of_mem_divisors hi) hd.ne'
  refine sum_bij (fun i _ => d/i) h1 ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb eq
    exact (h2 a ha).symm.trans ((congrArg (d/·) eq).trans (h2 b hb))
  · exact fun i hi => ⟨d/i,h1 i hi,h2 i hi⟩

def signal (u : ℕ → ℕ → ℂ) (f : Space B) (d : ℕ) :=
  (∑ m ∈ d.divisors, u d m * rowSum (row f m)) / (d:ℂ)

def lowModel (B : ℕ) (u : ℕ → ℕ → ℂ) : Space B →ₗ[ℂ] Space B where
  toFun f := vector B fun i => phase i.1 (-i.2.val) * signal u f i.1
  map_add' f k := by
    apply space_ext
    intro d hd hb x
    simp only [row_vector _ hd hb,row_add,signal,rowSum,mul_add,sum_add_distrib,add_div]
  map_smul' z f := by
    apply space_ext
    intro d hd hb x
    simp only [RingHom.id_apply,row_vector _ hd hb,row_smul,signal,rowSum,← mul_sum,
      mul_left_comm _ z, mul_div_assoc]

theorem model_row (u : ℕ → ℕ → ℂ) (f : Space B) (hd : 0 < d) (hb : d ≤ B) :
    row (lowModel B u f) d = phaseRow d (signal u f d) := by
  funext x
  simp only [lowModel,LinearMap.coe_mk,AddHom.coe_mk,row_vector _ hd hb,phaseRow]

theorem model_centered (u : ℕ → ℕ → ℂ) (hf : noMass f) :
    noMass (lowModel B u f) := by
  unfold noMass at *
  by_cases hb : 1 ≤ B
  · rw [model_row _ _ one_pos hb]
    funext x
    simp [phaseRow,signal,rowSum,hf]
  · exact row_out _ (fun h => hb (mem_Icc.mp h).2)

theorem model_pieces (u : ℕ → ℕ → ℂ) (f : Space B) (z : ℂ) (hd : 0 < d) (hb : d ≤ B) :
    row (z • lowModel B u f) d =
      ∑ g ∈ d.divisors, phaseRow d (z * u d (d/g) / d * rowSum (row f (d/g))) := by
  rw [sum_reverse hd (fun m => phaseRow d (z * u d m / d * rowSum (row f m)))]
  funext x
  rw [row_smul,model_row _ _ hd hb,signal]
  simp only [Finset.sum_apply,phaseRow,sum_div,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem model_block (hd : 0 < d) (hg : g ∣ d) (z : ℂ) (hz : ‖z‖ ≤ 1) (f : Row (d/g)) :
    powerRow (phaseRow d (z / d * rowSum f)) ≤ (1:ℝ)^2/g * powerRow f := by
  have hp := Nat.pos_of_dvd_of_pos hg hd
  refine (phase_power hd _).trans ?_
  rw [norm_mul,norm_div,Complex.norm_natCast,mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hz (Nat.cast_nonneg d)) 2)
    (rowSum_sq (quotient_pos hd hg) _) (sq_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg d)) ?_
  rw [Nat.cast_div_charZero hg]
  exact le_of_eq (by field_simp)

theorem model_norm (s : Scale ξ T) (u : ℕ → ℕ → ℂ) (hu : ∀ d m, ‖u d m‖ ≤ 1)
    (hs : ∀ d, 0 < d → high T d → ∀ m, u d m = 0) (f : Space B) :
    ‖lowModel B u f‖ ≤ growth T (gamma ξ) * ‖f‖ := by
  rw [← mul_one (growth ..)]
  refine low_matrix s f _ zero_le_one ?_ ?_
  · intro d hd hb ht
    rw [model_row u f hd hb]
    funext x
    simp [phaseRow,signal,hs d hd ht]
  · intro d hd hb _
    have he := model_pieces u f 1 hd hb
    simp only [one_smul,one_mul] at he
    exact ⟨_,he,fun g hg => model_block hd (Nat.dvd_of_mem_divisors hg) _ (hu d _) _⟩

def idealMap (B : ℕ) (T : ℝ) (ω : Weight N) (n h X : ℕ) :=
  (share n h:ℂ) • lowModel B (symbol T ω n h X)

theorem ideal_parts (T : ℝ) (ω : Weight N) (n h X : ℕ) (f : Space B)
    (hd : 0 < d) (hb : d ≤ B) :
    row (idealMap B T ω n h X f) d = ∑ g ∈ d.divisors, idealPiece T ω n h X d g f :=
  model_pieces _ _ _ hd hb

theorem symbol_high (ω : Weight N) (n h X : ℕ) (ht : high T d) (m : ℕ) :
    symbol T ω n h X d m = 0 := by simp [symbol,ht]

theorem ideal_high (ω : Weight N) (n h X : ℕ) (f : Space B)
    (hd : 0 < d) (hb : d ≤ B) (ht : high T d) : row (idealMap B T ω n h X f) d = 0 := by
  rw [ideal_parts _ _ _ _ _ _ hd hb]
  refine sum_eq_zero fun _ _ => ?_
  funext x
  simp [idealPiece,phaseRow,symbol_high ω n h X ht]

end

end Paper
end PierceResidues
