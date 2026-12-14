module

public import PiercePrior

/-!
# A bound for one pairing by the two available energies
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical ComplexConjugate

noncomputable section

variable {B a b d k : ℕ} {T ξ X : ℝ}

def account (ξ T : ℝ) (f : Row d) (q : ℕ → Row d) : ℝ :=
  powerRow f + (previous ξ T d).card * ∑ k ∈ previous ξ T d, powerRow (q k)

theorem account_nonneg (ξ T : ℝ) (f : Row d) (q : ℕ → Row d) : 0 ≤ account ξ T f q :=
  add_nonneg (powerRow_nonneg _) (mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => powerRow_nonneg _))

theorem account_ge (ξ T : ℝ) (f : Row d) (q : ℕ → Row d) : powerRow f ≤ account ξ T f q :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg fun _ _ => powerRow_nonneg _))

theorem account_max (h : Scale ξ T) (hb : log B ≤ T^50) {f : Space B} (hf : Prior ξ T f X)
    {q : ∀ d, ℕ → Row d} (hq : (∑ d ∈ Icc 1 B, ∑ k ∈ previous ξ T d, powerRow (q d k))
        ≤ growth T (60*ξ) * X^2) :
    ∑ d ∈ Icc 1 B, account ξ T (row f d) (q d) ≤ growth T (115*ξ) * X^2 := by
  unfold account
  rw [sum_add_distrib,power_total]
  have le : (∑ d ∈ Icc 1 B, (↑(previous ξ T d).card:ℝ) *
      ∑ k ∈ previous ξ T d, powerRow (q d k)) ≤ growth T (54*ξ) * (growth T (60*ξ) * X^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (growth_pos ..).le)
    rw [mul_sum]
    refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_right
      (previous_count h (mem_Icc.mp hd).1 (h.mono hb (mem_Icc.mp hd).1 (mem_Icc.mp hd).2))
      (sum_nonneg fun _ _ => powerRow_nonneg _)
  refine (add_le_add hf.norm le).trans ?_
  rw [← mul_assoc, growth_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (h.add_growth
    (by linarith [h.sizes.1,h.sizes.2,h.pos]) (by linarith [h.sizes.1,h.sizes.2])) (sq_nonneg _)

theorem kick_estimate (hd : 0 < d) (f : Row (source a d)) (q : Row (source b d)) :
    ‖pairing (kick a d f) (kick b d q)‖ ≤
      √(a.gcd d * powerRow f) * √(b.gcd d * powerRow q) :=
  (norm_pairing ..).trans (mul_le_mul (sqrt_le_sqrt (kick_power a hd f))
    (sqrt_le_sqrt (kick_power b hd q)) (sqrt_nonneg _) (sqrt_nonneg _))

theorem pairing_sum_left {ι : Type*} (s : Finset ι) (f : ι → Row d) (q : Row d) :
    pairing (∑ i ∈ s, f i) q = ∑ i ∈ s, pairing (f i) q := by
  simp only [pairing, Finset.sum_apply, map_sum, sum_mul]
  rw [sum_comm]

theorem project_pair (h : Scale ξ T) (hd : 0 < d)
    (ha : Last ξ T a d) (hb : Last ξ T b d) (ne : a ≠ b)
    (f : Row (source a d)) (q : Row (source b d))
    (w : ℕ → Row (source a d)) (x : ℕ → Row (source b d))
    (hw : ∑ k ∈ previous ξ T (source a d), w k = f)
    (hp : ∀ k ∈ previous ξ T (source a d), phased k (w k)) :
    ‖pairing (kick a d f) (kick b d q)‖ ≤
      √(a.gcd d * account ξ T f w) * √(b.gcd d * survey ξ T q) +
      √(a.gcd d * survey ξ T f) * √(b.gcd d * account ξ T q x) := by
  let j := shiftGcd a b d
  let g := a.gcd d/j
  let z := b.gcd d/j
  let u := a/j
  let v := b/j
  have r : ReducedPair a b d j g z (d/j) u v := reduce_pair a b hd
  by_cases hg : 0.025*T ≤ log g
  · obtain ⟨D,hD,hc,pr⟩ := wide_projection h.time.le ha r hg
    rw [wide_pairing hd r hD hc pr]
    refine le_trans (kick_estimate hd ..) (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
    exact mul_le_mul (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (account_ge ..) (by positivity)))
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (survey_zero (source_pos b hd) pr q) (by positivity)))
      (sqrt_nonneg _) (sqrt_nonneg _)
  by_cases hz : 0.025*T ≤ log z
  · obtain ⟨D,hD,hc,pr⟩ := wide_projection h.time.le hb r.flip hz
    rw [← Complex.norm_conj, pairing_symm, wide_pairing hd r.flip hD hc pr]
    refine le_trans (kick_estimate hd ..) (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
    rw [mul_comm]
    exact mul_le_mul (sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (survey_zero (source_pos a hd) pr f) (by positivity)))
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (account_ge ..) (by positivity)))
      (sqrt_nonneg _) (sqrt_nonneg _)
  have hu := r.short ha (lt_of_not_ge hg)
  have hv := r.flip.short hb (lt_of_not_ge hz)
  have hu' : 0 < u := Nat.pos_of_mul_pos_left (r.ja.symm ▸ ha.pos : 0 < j*u)
  have hv' : 0 < v := Nat.pos_of_mul_pos_left (r.jb.symm ▸ hb.pos : 0 < j*v)
  have hn : u ≠ v := fun he => ne (r.ja.symm.trans ((congrArg (j * ·) he).trans r.jb))
  let S := previous ξ T (source a d)
  have hi : ∀ k ∈ S, ‖pairing (kick a d (w k)) (kick b d q)‖ ≤
      √(a.gcd d * powerRow (w k)) * √(b.gcd d * survey ξ T q) := by
    intro k hk
    obtain ⟨hc,ht,h1,h2⟩ := mem_filter.mp hk
    have hk' := (mem_filter.mp hc).1
    obtain ⟨D,hD,cp,cv,ce,pr⟩ := close_projection h.time.le hu' hv' hn hu hv r
      (Nat.pos_of_mem_divisors hk') (Nat.dvd_of_mem_divisors hk') ht h1 h2
    rw [close_pairing hd r (Nat.dvd_of_mem_divisors hk') hD cp cv pr (hp k hk)]
    exact (kick_estimate hd ..).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (survey_ratio (source_pos b hd) pr hu' hv' hu hv cv ce q)
        (by positivity))) (sqrt_nonneg _))
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  conv_lhs => rw [← hw,kick_sum,pairing_sum_left]
  refine le_trans (norm_sum_le ..) (le_trans (sum_le_sum hi) ?_)
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le ?_) (sqrt_nonneg _)
  have eq (k : ℕ) : (√(a.gcd d * powerRow (w k)))^2 = a.gcd d * powerRow (w k) :=
    sq_sqrt (mul_nonneg (by positivity) (powerRow_nonneg _))
  have le := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun k => √(a.gcd d * powerRow (w k)))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,eq,← mul_sum] at le
  refine le.trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (powerRow_nonneg _)) (by positivity)

end

end Paper
end PierceResidues
