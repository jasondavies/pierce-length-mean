module

public import PiercePath

/-!
# The harmonic sum over each column of the conductor matrix
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {ξ T : ℝ} {d g m j B : ℕ}

theorem sum_toll (h : Scale ξ T) (B : ℕ) :
    ∑ g ∈ Icc 1 B, toll T g ≤ growth T (gamma ξ) := by
  have hp : 1 ≤ ⌊exp T⌋₊ := Nat.le_floor (by simpa using one_le_exp h.time.le)
  simp only [toll, ← sum_filter]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (t := Icc 1 ⌊exp T⌋₊)
    (fun g hg => ?_) (fun _ _ _ => by positivity))
    ((harmonic_initial hp).trans (le_trans ?_ h.small_loss))
  · obtain ⟨hg,hl⟩ := mem_filter.mp hg
    have gp := (mem_Icc.mp hg).1
    exact mem_Icc.mpr ⟨gp,Nat.le_floor ((log_le_iff_le_exp (Nat.cast_pos.mpr gp)).mp hl)⟩
  · exact add_le_add_right ((log_le_iff_le_exp (Nat.cast_pos.mpr hp)).mpr
      (Nat.floor_le (exp_pos _).le)) _

namespace Packet

def column (ξ T : ℝ) (F : ℕ → ℝ) (d : ℕ) :=
  ∑ g ∈ channels (ξ := ξ) (T := T) d, toll T g * F (d/g)

theorem column_nonneg {F : ℕ → ℝ} (hp : ∀ d, 0 ≤ F d) (d : ℕ) :
    0 ≤ column ξ T F d :=
  sum_nonneg fun _ _ => mul_nonneg (toll_nonneg ..) (hp _)

theorem column_total (h : Scale ξ T) (B : ℕ) {F : ℕ → ℝ} (hp : ∀ d, 0 ≤ F d) :
    ∑ d ∈ Icc 1 B, column ξ T F d ≤ growth T (gamma ξ) * ∑ m ∈ Icc 1 B, F m := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_toll h B)
    (sum_nonneg fun _ _ => hp _))
  unfold column
  rw [sum_sigma',sum_mul_sum,← sum_product']
  have prop : ∀ p ∈ (Icc 1 B).sigma (channels (ξ := ξ) (T := T)),
      0 < p.1 ∧ p.1 ≤ B ∧ p.2 ∣ p.1 := by
    intro p ht
    obtain ⟨hd,hg⟩ := mem_sigma.mp ht
    exact ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2,
      Nat.dvd_of_mem_divisors (mem_filter.mp hg).1⟩
  refine sum_injected (fun p => (p.2,p.1 / p.2)) ?_ ?_ (fun _ _ => le_rfl)
    (fun _ _ => mul_nonneg (toll_nonneg ..) (hp _))
  · intro p ht
    obtain ⟨hd,hb,hg⟩ := prop p ht
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hg hd,(Nat.le_of_dvd hd hg).trans hb⟩,
      mem_Icc.mpr ⟨quotient_pos hd hg,(Nat.div_le_self ..).trans hb⟩⟩
  · rintro ⟨d,g⟩ hd ⟨e,j⟩ he eq
    obtain ⟨rfl,eq'⟩ := Prod.mk.inj eq
    have hn : d = e := (Nat.mul_div_cancel' (prop _ hd).2.2).symm.trans
      ((congrArg (g*·) eq').trans (Nat.mul_div_cancel' (prop _ he).2.2))
    subst e
    rfl

theorem channels_dvd (hg : g ∈ channels (ξ := ξ) (T := T) d) : g ∣ d :=
  Nat.dvd_of_mem_divisors (mem_filter.mp hg).1

variable (P Q : Packet ξ T) {c b : ℕ → ℕ → ℂ}

theorem first_sum (h : MomentScale ξ T) (hd : 0 < d) (hj : j ∣ d)
    (hm : 0 < d/j) (hu : log (↑(d/j):ℝ) ≤ T^50) (hmB : d/j ≤ B)
    (hc : P.fits c) (hb : Q.fits b) (hs : Q.following b) (f : Space B) :
    powerRow (Q.parts b (P.op B c f) d j) ≤ growth T (54*ξ) *
      (growth T (-cutRate) * (toll T j * column ξ T (fun l => powerRow (row f l)) (d/j))) := by
  rw [← Q.piece_parts b hd hj, ← P.parts_sum c f hm hmB, Q.piece_sum]
  refine (powerRow_sum ..).trans (mul_le_mul (h.primes _ hm hu) ?_
    (sum_nonneg fun _ _ => powerRow_nonneg _) (growth_pos ..).le)
  rw [column,mul_sum,mul_sum]
  refine sum_le_sum fun g hg => ?_
  have hdv := channels_dvd hg
  rw [← P.piece_parts c hm hdv]
  exact P.path_cost Q h hd hj hm hdv hu hc hb hs _

theorem second_sum (h : MomentScale ξ T) (hd : 0 < d) (hu : log d ≤ T^50) (hdB : d ≤ B)
    (hc : P.fits c) (hb : Q.fits b) (hs : Q.following b) (f : Space B) :
    powerRow (row (Q.op B b (P.op B c f)) d) ≤ growth T (54*ξ) * (growth T (54*ξ) *
      (growth T (-cutRate) * column ξ T (column ξ T (fun l => powerRow (row f l))) d)) := by
  rw [← Q.parts_sum _ _ hd hdB]
  refine (powerRow_sum ..).trans (mul_le_mul (h.primes _ hd hu) ?_
    (sum_nonneg fun _ _ => powerRow_nonneg _) (growth_pos ..).le)
  rw [column,mul_sum,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hdv := channels_dvd hj
  have hm := quotient_pos hd hdv
  exact P.first_sum Q h hd hdv hm (h.mono hu hm (Nat.div_le_self ..))
    ((Nat.div_le_self ..).trans hdB) hc hb hs f

/-- The second bin uses the small gcd part on high conductors. All
deletions and scalar multipliers in the first bin remain arbitrary. -/
theorem minus_high (h : MomentScale ξ T) (hu : log B ≤ T^50)
    (hc : P.fits c) (hb : Q.fits b) (hs : Q.following b) (f : Space B) :
    ‖Q.op B b (P.op B c f)‖ ≤ growth T (-0.000000025) * ‖f‖ := by
  have hn : ∀ l, 0 ≤ powerRow (row f l) := fun _ => powerRow_nonneg _
  have ht := column_total h.toScale B hn
  have ht' := column_total h.toScale B (column_nonneg (ξ := ξ) (T := T) hn)
  have h1 := (growth_pos T (54*ξ)).le
  have h2 := (growth_pos T (-cutRate)).le
  have h3 := (growth_pos T (gamma ξ)).le
  refine le_of_sq_le_sq ?_ (mul_nonneg (growth_pos ..).le (norm_nonneg _))
  rw [← power_total,mul_pow,growth_pow,← power_total f]
  refine le_trans (sum_le_sum (fun d hd => P.second_sum Q h (mem_Icc.mp hd).1
    (h.mono hu (mem_Icc.mp hd).1 (mem_Icc.mp hd).2) (mem_Icc.mp hd).2 hc hb hs f)) ?_
  rw [← mul_sum, ← mul_sum, ← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (ht'.trans (mul_le_mul_of_nonneg_left ht h3)) h2) h1) h1) ?_
  simp only [← mul_assoc, growth_mul]
  exact mul_le_mul_of_nonneg_right ((growth_le h.time).mpr (by
    unfold cutRate
    push_cast
    linarith [h.sizes.1,h.sizes.2,h.small])) (sum_nonneg fun _ _ => hn _)

end Packet

end

end Paper
end PierceResidues
