module

public import PierceBlocks

/-!
# A single path through a high intermediate conductor
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {ξ T : ℝ} {a d g l m j B : ℕ} {b c : ℕ → ℕ → ℂ}

def toll (T : ℝ) (g : ℕ) := if log g ≤ T then 1/(g:ℝ) else 0

theorem toll_nonneg (T : ℝ) (g : ℕ) : 0 ≤ toll T g := by unfold toll; split <;> positivity

theorem quotient_pos (hd : 0 < d) (hg : g ∣ d) : 0 < d/g :=
  Nat.div_pos (Nat.le_of_dvd hd hg) (Nat.pos_of_dvd_of_pos hg hd)

namespace Packet
variable (P Q : Packet ξ T)

/-- The minus part, acting only on high input conductors. -/
def following (b : ℕ → ℕ → ℂ) := ∀ a ∈ Q.digits, ∀ d > 0, b a d ≠ 0 →
    0.05*T < log (source a d) ∧ 0.0001*T ≤ log (↑(a/a.gcd d):ℝ)

theorem path_cost (h : MomentScale ξ T) (hd : 0 < d) (hj : j ∣ d)
    (hm : 0 < d/j) (hg : g ∣ d/j) (hu : log (↑(d/j):ℝ) ≤ T^50)
    (hc : P.fits c) (hb : Q.fits b) (hs : Q.following b)
    (f : Row (d/j/g)) :
    powerRow (Q.piece b hd hj (P.piece c hm hg f)) ≤
      growth T (-cutRate) * (toll T j * (toll T g * powerRow f)) := by
  have hn := mul_nonneg (growth_pos T (-cutRate)).le
    (mul_nonneg (toll_nonneg T j) (mul_nonneg (toll_nonneg T g) (powerRow_nonneg f)))
  by_cases hq : ∀ a ∈ Q.byGcd d j, b a d = 0
  · rw [Q.piece_absent hd hj _ hq]
    simpa [powerRow] using hn
  by_cases hp : ∀ a ∈ P.byGcd (d/j) g, c a (d/j) = 0
  · rw [P.piece_absent hm hg _ hp,Q.piece_zero]
    simpa [powerRow] using hn
  push Not at hq hp
  obtain ⟨a,ha,za⟩ := hq
  obtain ⟨u,hu',_⟩ := hp
  have ha' := (mem_filter.mp ha).1
  have hu'' := (mem_filter.mp hu').1
  have hjt := (log_dvd (Q.positive ha') (Q.gcd_left ha)).trans (Q.top ha')
  have hgt := (log_dvd (P.positive hu'') (P.gcd_left hu')).trans (P.top hu'')
  have hm' := hs a ha' d hd za
  rw [source,(mem_filter.mp ha).2] at hm'
  have hn1 : log g < 0.001*T → 0 < P.width T g ∧ 0.0001*T ≤ log (P.width T g) := by
    intro hlg
    refine P.width_large h.toScale hu' ?_
    have hv := log_le_log (Nat.cast_pos.mpr P.pos) (Nat.cast_le.mpr (P.support u hu'').1)
    have gp := Nat.pos_of_dvd_of_pos hg hm
    have up := P.positive hu''
    rw [Nat.cast_div_charZero (P.gcd_left hu'), log_div (by positivity) (by positivity)]
    linarith [P.size,h.time]
  have hn2 := Q.width_large h.toScale ha hm'.2
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero (d/j) := ⟨hm.ne'⟩
  have : NeZero (d/j/g) := ⟨(quotient_pos hm hg).ne'⟩
  have : NeZero g := ⟨(Nat.pos_of_dvd_of_pos hg hm).ne'⟩
  have : NeZero j := ⟨(Nat.pos_of_dvd_of_pos hj hd).ne'⟩
  have he := two_energy h (Nat.div_dvd_of_dvd hg) (Nat.mul_div_cancel' hg).symm hm'.1 hu
    _ _ (P.economy h.toScale hm g hc) (Q.economy h.toScale hd j hb) hn1 hn2 f
  have hc' := Fourier.blocks_counting (Nat.div_dvd_of_dvd hg) (Nat.div_dvd_of_dvd hj)
    (Nat.mul_div_cancel' hg).symm (Nat.mul_div_cancel' hj).symm _ _ f _ (growth_pos ..).le he
  simp only [powerRow,unitsAt_all,P.scaled_consecutive Q h.toScale hd hj hm hg hc hb,
    toll, ite_eq_left hjt, ite_eq_left hgt]
  refine hc'.trans (le_of_eq ?_)
  ring

end Packet

end

end Paper
end PierceResidues
