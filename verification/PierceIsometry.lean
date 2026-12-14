module

public import PierceBasis

/-!
# The common digit for general admissible vectors

The same choice of the uniform residue is used for every summand,
even when the entering denominators differ.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset ZMod AddChar
open scoped Classical ComplexConjugate

noncomputable section

variable {n m N a B Q : ℕ} {f g : Space B}

theorem step_modulus (c : Cell) (hc : 0 < c.modulus) (ha : 0 < a) :
    0 < (c.step a).modulus ∧ (c.step a).modulus ≤ c.modulus * a := by
  refine ⟨Nat.mul_pos hc ?_, Nat.mul_le_mul_left _ (Nat.div_le_self _ _)⟩
  exact Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ ha)

theorem push_inner (hn : 0 < n) (hm : 0 < m) (ha : 0 < a) (hb : Q*a ≤ B)
    (hf : Supports n Q f) (hg : Supports m Q g) :
    inner ℂ (push B n a f) (push B m a g) * (Nat.lcm (n.gcd a) (m.gcd a) : ℂ) =
      inner ℂ f g * a := by
  refine wave_induction (p := fun v => inner ℂ (push B n a v) (push B m a g) *
    (Nat.lcm (n.gcd a) (m.gcd a) : ℂ) = inner ℂ v g * a) hf ?_ ?_ ?_ ?_
  · simp
  · intro v w hv hw
    rw [map_add, inner_add_left, inner_add_left, add_mul, hv, hw, add_mul]
  · intro z v hv
    rw [_root_.map_smul, inner_smul_left, inner_smul_left, mul_assoc, hv, mul_assoc]
  · intro c cn cp cq ck
    refine wave_induction (p := fun v => inner ℂ (push B n a (wave B c)) (push B m a v) *
      (Nat.lcm (n.gcd a) (m.gcd a) : ℂ) = inner ℂ (wave B c) v * a) hg ?_ ?_ ?_ ?_
    · simp
    · intro v w hv hw
      rw [map_add, inner_add_right, inner_add_right, add_mul, hv, hw, add_mul]
    · intro z v hv
      rw [_root_.map_smul, inner_smul_right, inner_smul_right, mul_assoc, hv, mul_assoc]
    · intro d dm _ _ dk
      subst n
      subst m
      obtain ⟨p,q⟩ := step_modulus c cp ha
      have cs : c.modulus ≤ B := (cq.trans (Nat.le_mul_of_pos_right _ ha)).trans hb
      have hs := q.trans ((Nat.mul_le_mul_right _ cq).trans hb)
      rw [push_wave c hn ck, push_wave d hm dk, wave_inner _ _ p hs, wave_inner _ _ cp cs]
      have e := common_ending c d hn hm ck dk [a] (by simpa)
      simp only [List.prod_cons, List.prod_nil, mul_one, Cell.run, List.foldl_cons,
        List.foldl_nil] at e
      exact_mod_cast e

theorem push_norm_sq (hn : 0 < n) (ha : 0 < a) (hb : Q*a ≤ B) (hf : Supports n Q f) :
    ‖push B n a f‖^2 * (n.gcd a : ℝ) = ‖f‖^2 * (a : ℝ) := by
  have e := push_inner hn hn ha hb hf hf
  rw [Nat.lcm_self] at e
  apply Complex.ofReal_injective
  have h (v : Space B) : inner ℂ v v = (↑(‖v‖^2) : ℂ) := by simp [pow_two]
  simpa only [h, Complex.ofReal_mul, Complex.ofReal_natCast] using e

theorem push_pair (hn : n ∣ N) (hm : m ∣ N) (hN : 0 < N) (ha : 0 < a) (hb : Q*a ≤ B)
    (hf : Supports n Q f) (hg : Supports m Q g) :
    inner ℂ (push B n a f) (push B m a g) =
      (a : ℂ)/N * ∑ z : Fin N,
        inner ℂ ((mult (n.gcd a) z : ℂ) • f) ((mult (m.gcd a) z : ℂ) • g) := by
  have hn' := Nat.pos_of_dvd_of_pos hn hN
  have hm' := Nat.pos_of_dvd_of_pos hm hN
  have l : (Nat.lcm (n.gcd a) (m.gcd a) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.lcm_pos (Nat.gcd_pos_of_pos_left a hn') (Nat.gcd_pos_of_pos_left a hm')).ne'
  have p : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e := congrArg Complex.ofReal (divisible_pair hN
    ((Nat.gcd_dvd_left n a).trans hn) ((Nat.gcd_dvd_left m a).trans hm))
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_natCast] at e
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← sum_mul]
  rw [sum_congr rfl (fun _ _ => mul_comm _ _), e]
  rw [← mul_left_inj' l, push_inner hn' hm' ha hb hf hg]
  field_simp


theorem push_diagonal {ι : Type*} (s : Finset ι) (v : ι → Space B) (d : ι → ℕ)
    (hN : 0 < N) (ha : 0 < a) (hb : Q*a ≤ B)
    (hd : ∀ i ∈ s, d i ∣ N) (hv : ∀ i ∈ s, Supports (d i) Q (v i)) :
    ‖∑ i ∈ s, push B (d i) a (v i)‖ ^ 2 =
      (a : ℝ) / N * ∑ z : Fin N,
        ‖∑ i ∈ s, (mult ((d i).gcd a) z : ℂ) • v i‖ ^ 2 := by
  apply Complex.ofReal_injective
  have h (x : Space B) : (↑(‖x‖^2) : ℂ) = inner ℂ x x := by simp [pow_two]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_sum, h, sum_inner, inner_sum]
  rw [sum_comm (s := @univ (Fin N) _) (t := s), mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s := @univ (Fin N) _) (t := s), mul_sum]
  exact sum_congr rfl fun j hj => push_pair (hd j hj) (hd i hi) hN ha hb (hv j hj) (hv i hi)

theorem push_norm (hn : 0 < n) (ha : 0 < a) (hb : Q*a ≤ B) (hf : Supports n Q f) :
    ‖push B n a f‖ ≤ Real.sqrt a * ‖f‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm, ← push_norm_sq hn ha hb hf]
  exact le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast Nat.gcd_pos_of_pos_left a hn)

end

end Paper
end PierceResidues
