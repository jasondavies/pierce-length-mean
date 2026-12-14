module

public import PierceAlphabet

/-!
# The exact block of the Pierce operator
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter ZMod
open scoped Classical

noncomputable section

open PierceResidues.Fourier

variable {ξ T : ℝ} {a d g l m j B : ℕ} {c : ℕ → ℕ → ℂ}

namespace Packet
variable (P : Packet ξ T)

def piece (c : ℕ → ℕ → ℂ) (hd : 0 < d) (hg : g ∣ d) (f : Row (d/g)) : Row d :=
  fun x => phase d (-(x:ZMod d)) *
    ∑ a : ↥(P.byGcd d g), c a d * f (-unitOfCoprime _ (P.gcd_coprime hd a.property) *
      unitsMap (Nat.div_dvd_of_dvd hg) x)

theorem piece_sum {ι : Type*} (s : Finset ι) (c : ℕ → ℕ → ℂ) (hd : 0 < d) (hg : g ∣ d)
    (F : ι → Row (d/g)) :
    P.piece c hd hg (∑ i ∈ s, F i) = ∑ i ∈ s, P.piece c hd hg (F i) := by
  funext x
  simp only [piece, Finset.sum_apply, mul_sum]
  rw [sum_comm]

theorem piece_zero (c : ℕ → ℕ → ℂ) (hd : 0 < d) (hg : g ∣ d) :
    P.piece c hd hg 0 = 0 := by
  ext x
  simp [piece]

theorem piece_absent (hd : 0 < d) (hg : g ∣ d) (f : Row (d/g))
    (hz : ∀ a ∈ P.byGcd d g, c a d = 0) : P.piece c hd hg f = 0 := by
  funext x
  simp only [piece, Pi.zero_apply]
  rw [sum_eq_zero (fun a _ => by rw [hz _ a.property,zero_mul]), mul_zero]

theorem piece_parts (c : ℕ → ℕ → ℂ) (hd : 0 < d) (hg : g ∣ d) (f : Space B) :
    P.piece c hd hg (row f (d/g)) = P.parts c f d g := by
  funext x
  rw [parts,rowPart,← sum_coe_sort,Finset.sum_apply,piece,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, kick_eval _ hd, mul_left_comm]
  obtain ⟨a,ha⟩ := a
  have he : a.gcd d = g := (mem_filter.mp ha).2
  subst g
  rfl

theorem piece_scaled [NeZero d] [NeZero g] (h : Scale ξ T) (hd : 0 < d) (hg : g ∣ d)
    (hc : P.fits c) (f : Row (d/g)) (x : (ZMod d)ˣ) :
    P.piece c hd hg f x =
      phasedLift (Nat.div_dvd_of_dvd hg) ((P.alpha h hd g hc).applyConv f) x / (g:ℂ) := by
  have hg' : (g:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne g
  simp only [piece, phase_eq, phasedLift, mode, Nat.cast_one, one_mul,
    Alphabet.applyConv, conv, alpha, mul_sum, sum_div]
  exact sum_congr rfl fun _ _ => by field_simp

theorem scaled_consecutive [NeZero d] [NeZero j] [NeZero g] [NeZero (d/j)]
    (Q : Packet ξ T) (h : Scale ξ T) (hd : 0 < d) (hj : j ∣ d) (hm : 0 < d/j) (hg : g ∣ d/j)
    (hc : P.fits c) {b : ℕ → ℕ → ℂ} (hb : Q.fits b) (f : Row (d/j/g)) (x : (ZMod d)ˣ) :
    Q.piece b hd hj (P.piece c hm hg f) x =
      phasedLift (Nat.div_dvd_of_dvd hj) (twoBlocks (Nat.div_dvd_of_dvd hg)
        (P.alpha h hm g hc) (Q.alpha h hd j hb) f) x / ((j:ℂ)*g) := by
  rw [Q.piece_scaled h hd hj hb]
  simp only [twoBlocks, phasedLift, mode, Alphabet.applyConv, conv,
    P.piece_scaled h hm hg hc, mul_div_assoc', ← sum_div]
  ring

end Packet

end

end Paper
end PierceResidues
