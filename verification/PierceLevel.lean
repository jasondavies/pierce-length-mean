module

public import PierceMoments

/-!
# Uniform bounds for the exceptional characters in a coset
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter

noncomputable section

open PierceResidues.Fourier

variable {ξ T : ℝ} {Z r n m : ℕ} {X : Type} [Fintype X]

def cutRate : ℝ := 0.0000001

def Threshold (T : ℝ) := growth T (-cutRate)

theorem threshold_pos (T : ℝ) : 0 < Threshold T := growth_pos ..

theorem order_rank (h : MomentScale ξ T) (hr : OrderAt T Z n r)
    (hl : 0.001*T ≤ log n) :
    2 * (rankBound ξ T r : ℝ) * (growth T (4*gamma ξ)^r)^2 / Threshold T^(2*r)
      ≤ exp (0.1 * log n) := by
  have hp := hr.pos
  have hg := growth_pos T (4*gamma ξ)
  have ht := threshold_pos T
  have hn : 0 < rankBound ξ T r := by unfold rankBound; positivity
  rw [← log_le_iff_le_exp (by positivity), log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, growth_log, log_pow, Threshold, growth_log, cutRate]
  push_cast
  have h1 : log 2 ≤ gamma ξ*T := (log_le_iff_le_exp (by norm_num)).mpr
    ((show (2:ℝ) ≤ 100000*T by linarith [h.large]).trans h.cheap)
  have rt := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) h.time.le
  have ga := h.sizes.1.trans (h.sizes.2.trans h.small)
  linarith only [h1, log_rank h hr, hl, hr.cost,h.time,
    mul_le_mul_of_nonneg_right ga h.time.le, mul_le_mul_of_nonneg_right ga rt,
    mul_le_mul_of_nonneg_right h.small rt]

theorem residue_factor (hr : OrderAt T Z n r) :
    ((Z^r/n+1 : ℕ):ℝ) * n ≤ 2 * (Z:ℝ)^r := by
  have hb := Nat.add_le_add (Nat.div_mul_le_self (Z^r) n) hr.level
  rw [← Nat.succ_mul, ← two_mul] at hb
  exact_mod_cast hb

theorem alphabet_card (d : Alphabet m X) : Fintype.card X ≤ d.Z := by
  have ha : (univ : Finset X).card ≤ (Icc 1 d.Z).card :=
    card_le_card_of_injOn d.v (fun i _ => mem_Icc.mpr ⟨d.hpos i,d.hz i⟩) d.hin.injOn
  simpa using ha

structure Economical (ξ T : ℝ) (d : Alphabet m X) : Prop where
  bits : d.K = maxBits T
  cutoff : d.P = primeCut T
  copies : d.A = copyLimit ξ T
  cap : d.W * d.Z ≤ growth T (4*gamma ξ)
  nonneg : 0 ≤ d.W
  mass : d.mass ≤ growth T (4*gamma ξ)

theorem coset_bound (h : MomentScale ξ T) (hn : 0 < n) (hl : 0.001*T ≤ log n)
    (hu : log n ≤ T^50) (d : Alphabet m X) (he : Economical ξ T d)
    (hz : 0 < d.Z) (hz' : 0.0001*T ≤ log d.Z) :
    ∃ r : ℕ, 0 < r ∧ d.bound n r (Threshold T) ≤ exp (0.1 * log n) := by
  obtain ⟨r,hr⟩ := choose_order h.toScale hn hl hu hz hz'
  refine ⟨r,hr.pos,le_trans ?_ (order_rank h hr hl)⟩
  have hw := he.nonneg
  have ha := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _)
    (Nat.cast_le.mpr (alphabet_card d)) r
  have hf := pow_le_pow_left₀ (by positivity) he.cap r
  have hg := growth_pos T (4*gamma ξ)
  have ht := threshold_pos T
  unfold Alphabet.bound
  rw [he.bits,he.cutoff,he.copies,Nat.cast_mul]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right ha (by positivity)) ?_
  calc
    _ = (((d.Z^r/n+1 : ℕ):ℝ) * n) *
        ((rankBound ξ T r:ℝ) * ((d.Z:ℝ)^r * (d.W^r)^2)) := by
          unfold rankBound
          ring
    _ ≤ 2 * (d.Z:ℝ)^r * ((rankBound ξ T r:ℝ) * ((d.Z:ℝ)^r * (d.W^r)^2)) :=
      mul_le_mul_of_nonneg_right (residue_factor hr) (by positivity)
    _ = 2 * (rankBound ξ T r : ℝ) * ((d.W * d.Z)^r)^2 := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hf _) (by positivity)

end

end Paper
end PierceResidues
