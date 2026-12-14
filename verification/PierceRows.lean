module

public import PierceSeparation

/-!
# Individual Fourier rows of digit operators
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset ZMod AddChar
open scoped Classical ComplexConjugate

noncomputable section

variable {m n l d a b k D B : ℕ}

def pairing (f g : Row d) := ∑ x ∈ unitsAt d, conj (f x) * g x

def powerRow (f : Row d) := ∑ x ∈ unitsAt d, ‖f x‖^2

theorem powerRow_nonneg (f : Row d) : 0 ≤ powerRow f := sum_nonneg fun _ _ => sq_nonneg _

theorem pairing_symm (f g : Row d) : conj (pairing f g) = pairing g f := by
  simp only [pairing, map_sum, map_mul, starRingEnd_self_apply, mul_comm]

theorem norm_pairing (f g : Row d) : ‖pairing f g‖ ≤ √(powerRow f) * √(powerRow g) := by
  refine (norm_sum_le ..).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  rw [← Real.sqrt_mul (powerRow_nonneg f)]
  exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq _ _ _)

theorem powerRow_smul (f : Row d) (z : ℂ) : powerRow (z • f) = ‖z‖^2 * powerRow f := by
  simp only [powerRow, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_sum]

theorem pairing_smul (f g : Row d) (z w : ℂ) :
    pairing (z • f) (w • g) = conj z * w * pairing f g := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, map_mul, mul_sum]
  exact sum_congr rfl fun _ _ => mul_mul_mul_comm ..

theorem power_total (f : Space B) : ∑ d ∈ Icc 1 B, powerRow (row f d) = ‖f‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, univ_eq_attach]
  simp only [powerRow, row]
  rw [sum_sigma']
  change ∑ x ∈ region B, ‖entry f x‖^2 = _
  rw [← sum_attach]
  refine sum_congr rfl (fun i _ => ?_)
  rw [entry, dite_eq_left i.property]

def turn (a : ℕ) (hd : 0 < d) : (ZMod (source a d))ˣ :=
  -unitOfCoprime _ (red_unit a hd)

def kick (a d : ℕ) (f : Row (source a d)) : Row d :=
  fun x => if hd : 0 < d then phase d (-(x:ZMod d)) * f (preunit a hd x) else 0

theorem kick_eval (a : ℕ) (hd : 0 < d) (f : Row (source a d)) (x : (ZMod d)ˣ) :
    kick a d f x = phase d (-(x:ZMod d)) * f (preunit a hd x) := by
  rw [kick, dite_eq_left hd]

theorem kick_twisted [NeZero d] (a : ℕ) (f : Row (source a d)) :
    kick a d f = Fourier.twisted (source_dvd a d) (turn a (NeZero.pos d)) 1 f := by
  funext x
  rw [kick_eval a (NeZero.pos _), phase_eq, Fourier.twisted, Nat.cast_one, one_mul]
  rfl

theorem kick_smul (a d : ℕ) (z : ℂ) (f : Row (source a d)) :
    kick a d (z • f) = z • kick a d f := by
  funext x
  simp only [kick, Pi.smul_apply, smul_eq_mul]
  split <;> ring

theorem kick_sum {ι : Type*} (s : Finset ι) (a d : ℕ) (f : ι → Row (source a d)) :
    kick a d (∑ i ∈ s, f i) = ∑ i ∈ s, kick a d (f i) := by
  funext x
  simp only [kick, Finset.sum_apply]
  split <;> simp [*,mul_sum]

theorem transport_row (a : ℕ) (k : ℕ → ℂ) (f : Space B) (hd : 0 < d) (hb : d ≤ B) :
    row (transport B a k f) d = k d • kick a d (row f (source a d)) := by
  funext x
  rw [row_transport _ _ _ hd hb, Pi.smul_apply, smul_eq_mul, kick_eval _ hd]

theorem kick_power (a : ℕ) (hd : 0 < d) (f : Row (source a d)) :
    powerRow (kick a d f) ≤ (a.gcd d:ℝ) * powerRow f := by
  have := NeZero.mk hd.ne'
  have := NeZero.mk (source_pos a hd).ne'
  have := NeZero.mk (Nat.gcd_pos_of_pos_right a hd).ne'
  simp only [powerRow, unitsAt_all, kick_eval a hd, norm_mul, phase_norm, one_mul, preunit]
  rw [Fourier.lift_norm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Fourier.lift_bound (source_dvd ..) (source_mul a d).symm)) (by positivity)

def sliceRow (D r : ℕ) (f : Row d) : Row d :=
  if h : 0 < d ∧ D ∣ d then
    letI : NeZero d := NeZero.mk h.1.ne'
    Fourier.fiberProj (Nat.div_dvd_of_dvd h.2) r f
  else 0

theorem sliceRow_eq [NeZero d] (hd : D ∣ d) (r : ℕ) (f : Row d) :
    sliceRow D r f = Fourier.fiberProj (Nat.div_dvd_of_dvd hd) r f := by
  rw [sliceRow, dite_eq_left (And.intro (NeZero.pos d) hd)]


theorem sliceRow_smul (D r : ℕ) (z : ℂ) (f : Row d) :
    sliceRow D r (z • f) = z • sliceRow D r f := by
  unfold sliceRow
  split
  · funext x
    simp only [Pi.smul_apply, smul_eq_mul, Fourier.fiberProj, mul_left_comm _ z,
      ← mul_sum, mul_div_assoc]
  · simp

theorem sliceRow_sum {ι : Type*} (s : Finset ι) (D r : ℕ) (f : ι → Row d) :
    sliceRow D r (∑ i ∈ s, f i) = ∑ i ∈ s, sliceRow D r (f i) := by
  unfold sliceRow
  split
  · funext x
    simp only [Finset.sum_apply, Fourier.fiberProj, mul_sum, div_eq_mul_inv, sum_mul]
    rw [sum_comm]
  · simp

theorem powerRow_sum {ι : Type*} (s : Finset ι) (f : ι → Row d) :
    powerRow (∑ i ∈ s, f i) ≤ (s.card:ℝ) * ∑ i ∈ s, powerRow (f i) := by
  simp only [powerRow, Finset.sum_apply]
  rw [sum_comm (s := s), mul_sum]
  refine sum_le_sum fun x _ => ?_
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _) ?_
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖f i x‖)

theorem powerRow_weighted {ι : Type*} (s : Finset ι) (f : ι → Row d) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (c : ι → ℂ) (hc : ∀ i ∈ s, ‖c i‖ ≤ w i) :
    powerRow (∑ i ∈ s, c i • f i) ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * powerRow (f i) := by
  simp only [powerRow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm (s := s)]
  simp only [← mul_sum]
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _) ?_
  refine weight_sq s _ _ _ hw (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) ?_
  intro i hi
  rw [norm_mul, mul_pow, ← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc _ hi) _) (sq_nonneg _)

end

end Paper
end PierceResidues
