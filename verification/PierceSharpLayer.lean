module

public import PierceProposition

/-!
# The exponent 9/2 from the squared majorant in (4.9)
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {x ε : ℝ} {k : ℕ} {F : States n B} {f : Space B}

def profileSize (T : ℝ) :=
  √(∑ d ∈ Icc 1 ⌊exp (4*T)⌋₊, profile 2 d ^ 2 / (d:ℝ))

theorem profileSize_nonneg (T : ℝ) : 0 ≤ profileSize T := sqrt_nonneg _

theorem profileSize_bound (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, profileSize T ≤ poly T (4.5+ε) := by
  filter_upwards [eventually_ge_atTop 1,poly_constant (by positivity : 0 < 2*ε)
    (140^9 * exp profileRemainder)] with T ht hh
  refine sqrt_le_iff.mpr ⟨(poly_pos ..).le,?_⟩
  refine (profile_total ht).trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans
    (le_of_eq ?_))
  rw [← poly_nat (by positivity) 9,poly_mul,sq,poly_mul]
  congr 1
  push_cast
  ring

theorem harmonic_uniform (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, 0 < N → log N ≤ T^50 → harmonic N ≤ poly T ε := by
  filter_upwards [eventually_ge_atTop (exp 1),tendsto_log_atTop.eventually (exp_absorb he 406)]
    with T ht h N hn hl
  have hb : 1 ≤ log T := by
    exact (le_log_iff_exp_le ((exp_pos _).trans_le ht)).mpr ht
  refine le_trans ?_ h
  by_cases hp : 1 ≤ log N
  · have hv := log_le_log (by linarith : 0 < log N) hl
    rw [log_pow] at hv
    norm_num at hv
    linarith [harmonic_bound hn hp]
  have hsub : N.divisors ⊆ Icc 1 N := fun d hd => mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hd,Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)⟩
  have hh : harmonic N ≤ 1 + log N :=
    (sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => 1/(d:ℝ)) hsub (fun _ _ _ => by positivity)).trans (harmonic_initial hn)
  linarith

theorem envelope.sharp_norm (he : 0 ≤ M) (hf : envelope (profile k) f M)
    (hs : bounded (4*T) f) (hi : k ≤ 2) :
    ‖f‖ ≤ profileSize T * M := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (profileSize_nonneg _) he)
  rw [← power_total,mul_pow,profileSize,sq_sqrt (sum_nonneg fun _ _ => by positivity),sum_mul]
  rw [← sum_filter_of_ne (p := fun d => row f d ≠ 0) (by
    intro d _ h
    exact fun he => h (by rw [he,powerRow_zero]))]
  refine sum_injected id ?_ Function.injective_id.injOn ?_ (fun _ _ => by positivity)
  · intro d hd
    obtain ⟨hd,ne⟩ := mem_filter.mp hd
    have hp := (mem_Icc.mp hd).1
    exact mem_Icc.mpr ⟨hp,Nat.le_floor ((log_le_iff_le_exp (Nat.cast_pos.mpr hp)).mp (hs _ ne))⟩
  · intro d hd
    refine (hf.row_bound (mem_Icc.mp (mem_filter.mp hd).1).1).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (profile_nonneg ..) (profile_mono hi _) _) (Nat.cast_nonneg _)) (sq_nonneg _)

theorem Layer.sharp_norm (h : Layer x (profile k) F M)
    (hx : x ≤ 4*T) (hk : k ≤ 2) (C : ℕ) : budget C F ≤ profileSize T*M := by
  obtain ⟨hf,u,hu,hs,he⟩ := h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (profileSize_nonneg _))
  rw [mul_sum]
  exact budget_bound fun r R => (he r R).sharp_norm (hu r) ((hf r R).mono hx) hk

/-- Maximal absolute Fourier coordinate, with zero for an empty space. -/
def coordinateMax (f : Space B) :=
  (insert 0 ((region B).image (fun i => ‖entry f i‖))).max' (insert_nonempty ..)

theorem coordinateMax_nonneg (f : Space B) : 0 ≤ coordinateMax f :=
  le_max' _ _ (mem_insert_self ..)

theorem coordinateMax_cap (f : Space B) : capRow f (coordinateMax f) := by
  intro d hd y
  by_cases hb : d ≤ B
  · unfold coordinateMax
    apply le_max'
    exact mem_insert_of_mem (mem_image_of_mem (fun i => ‖entry f i‖)
      ((mem_region (i := ⟨d,y⟩)).mpr ⟨hd,hb⟩))
  rw [row_out f (fun h => hb (mem_Icc.mp h).2),Pi.zero_apply,norm_zero]
  exact coordinateMax_nonneg _

theorem coordinateMax_le (h : capRow f M) (hm : 0 ≤ M) : coordinateMax f ≤ M := by
  apply (max'_le_iff ..).mpr
  intro y hy
  rcases mem_insert.mp hy with rfl|hy
  · exact hm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact h _ (mem_region.mp hi).1 i.2

def entrySize (j : ℕ) (f : Div n → Space B) :=
  seedSize j (volume f) (∑ r, coordinateMax (f r))

theorem entrySize_pos (j : ℕ) (f : Div n → Space B) : 0 ≤ entrySize j f := by
  unfold entrySize seedSize
  split
  · exact volume_pos _
  · exact sum_nonneg fun _ _ => coordinateMax_nonneg _

theorem entrySize_mono (hj : 2 ≤ j) (f : Div n → Space B) :
    entrySize (j+1) f ≤ entrySize j f := by
  simp only [entrySize,seedSize,ite_eq_right (show j+1 ≠ 2 by omega)]
  split
  · exact sum_le_sum fun _ _ => coordinateMax_le (cap_norm _) (norm_nonneg _)
  · exact le_rfl

end

end Paper
end PierceResidues
