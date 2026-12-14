module

public import PierceTheorems

/-!
# The common-word overlap identity for arbitrary complex densities
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


variable {m : ℕ} {f g : Space B} {l : List ℕ}

theorem word_modulus (c : Cell) (hp : 0 < c.den) (hc : 0 < c.modulus) (hl : 0 < l.prod) :
    0 < (c.run l).modulus ∧ (c.run l).modulus ≤ c.modulus*l.prod := by
  rw [(run_formula c hp l).2]
  refine ⟨Nat.mul_pos hc ?_, Nat.mul_le_mul_left _ (Nat.div_le_self ..)⟩
  exact Nat.div_pos (Nat.le_of_dvd hl (Nat.gcd_dvd_right ..)) (Nat.gcd_pos_of_pos_right _ hl)

/-- Lemma 2.1. Every finite family of Fourier coordinates can use a
common bound B large enough that neither word action is truncated. -/
theorem common_word_inner (hn : 0 < n) (hm : 0 < m) (hl : 0 < l.prod) (hb : Q*l.prod ≤ B)
    (hf : Supports n Q f) (hg : Supports m Q g) :
    inner ℂ (sequenceMap B n l f) (sequenceMap B m l g) *
      (Nat.lcm (n.gcd l.prod) (m.gcd l.prod) : ℂ) = inner ℂ f g * l.prod := by
  refine wave_induction (p := fun v => inner ℂ (sequenceMap B n l v) (sequenceMap B m l g) *
    (Nat.lcm (n.gcd l.prod) (m.gcd l.prod) : ℂ) = inner ℂ v g * l.prod) hf ?_ ?_ ?_ ?_
  · simp
  · intro v w hv hw
    rw [map_add,inner_add_left,inner_add_left,add_mul,hv,hw,add_mul]
  · intro z v hv
    rw [_root_.map_smul,inner_smul_left,inner_smul_left,mul_assoc,hv,mul_assoc]
  · intro c cn cp cq ck
    refine wave_induction (p := fun v => inner ℂ (sequenceMap B n l (wave B c))
      (sequenceMap B m l v) * (Nat.lcm (n.gcd l.prod) (m.gcd l.prod) : ℂ) =
        inner ℂ (wave B c) v * l.prod) hg ?_ ?_ ?_ ?_
    · simp
    · intro v w hv hw
      rw [map_add,inner_add_right,inner_add_right,add_mul,hv,hw,add_mul]
    · intro z v hv
      rw [_root_.map_smul,inner_smul_right,inner_smul_right,mul_assoc,hv,mul_assoc]
    · intro d dm _ _ dk
      subst n
      subst m
      obtain ⟨p,q⟩ := word_modulus c hn cp hl
      have cs : c.modulus ≤ B := (cq.trans (Nat.le_mul_of_pos_right _ hl)).trans hb
      have hs := q.trans ((Nat.mul_le_mul_right _ cq).trans hb)
      rw [sequenceMap_wave c hn ck,sequenceMap_wave d hm dk,wave_inner _ _ p hs,
        wave_inner _ _ cp cs]
      exact_mod_cast common_ending c d hn hm ck dk l hl


end

end Paper
end PierceResidues
