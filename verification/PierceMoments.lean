module

public import PierceDistinct
public import PierceSpectrum

/-!
# Orders of the character moments and their divisor factors
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter

noncomputable section

variable {ξ T : ℝ} {Z r n m : ℕ} {X : Type} [Fintype X]

structure MomentScale (ξ T : ℝ) : Prop extends Scale ξ T where
  slow : exp (0.1 * log T) * (2 * log T) ≤ ξ * T

theorem moments_eventually (hx : Tiny ξ) : ∀ᶠ T : ℝ in atTop, MomentScale ξ T := by
  filter_upwards [scale_eventually hx, slow_product hx.pos 2] with T h g
  exact ⟨h,g⟩

def maxBits (T : ℝ) := ⌈4*T⌉₊

theorem maxBits_bound (h : Scale ξ T) : log ((maxBits T:ℝ) + 1) ≤ 2 * log T := by
  have he := Nat.ceil_lt_add_one (show 0 ≤ 4*T by linarith [h.large])
  rw [← Nat.cast_ofNat (n := 2), ← log_pow]
  unfold maxBits
  exact log_le_log (by positivity) (by nlinarith [h.large])

theorem maxBits_room (_h : Scale ξ T) (hz : log Z ≤ 2*T) : Z ≤ 2 ^ maxBits T := by
  rcases Nat.eq_zero_or_pos Z with rfl | hz'
  · exact Nat.zero_le _
  have hlo : (1:ℝ)/2 ≤ log 2 := by
    have he := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at he
    linarith
  have hh : (Z:ℝ) ≤ 2 ^ maxBits T := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow]
    exact hz.trans (by unfold maxBits; nlinarith [Nat.le_ceil (4*T)])
  exact_mod_cast hh

structure OrderAt (T : ℝ) (Z n r : ℕ) : Prop where
  pos : 0 < r
  level : n ≤ Z^r
  cost : r*T ≤ 11000 * log n
  size : log r ≤ 55 * log T

theorem choose_order (h : Scale ξ T) (hn : 0 < n) (hl : 0.001*T ≤ log n)
    (hu : log n ≤ T^50) (hz : 0 < Z) (hz' : 0.0001*T ≤ log Z) :
    ∃ r : ℕ, OrderAt T Z n r := by
  have lp : 0 < log Z := by linarith [h.large]
  have np : 0 < log n := by linarith [h.large]
  let r := ⌈log n / log Z⌉₊
  have hp : 0 < r := Nat.ceil_pos.mpr (by positivity)
  have lo : log n ≤ r * log Z := (div_le_iff₀ lp).mp (Nat.le_ceil _)
  have hi : ((r:ℝ)-1) * log Z ≤ log n := by
    rw [← le_div_iff₀ lp]
    have he : (r:ℝ) < log n / log Z + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hc : (r:ℝ)*T ≤ 11000 * log n := by
    have := mul_le_mul_of_nonneg_left hz' (show 0 ≤ (r:ℝ)-1 by
      have : (1:ℝ) ≤ r := by exact_mod_cast hp
      linarith)
    linarith
  refine ⟨r,hp,?_,hc,?_⟩
  · have hh : (n:ℝ) ≤ (Z:ℝ)^r := by
      rw [← log_le_log_iff (by positivity) (by positivity), log_pow]
      exact lo
    exact_mod_cast hh
  · have bound : (r:ℝ) ≤ T^55 := by
      have h1 : (r:ℝ) ≤ 11000 * T^50 := by nlinarith [h.large]
      have h2 : 11000 ≤ T^5 := le_trans (by norm_num : (11000:ℝ) ≤ 100^5)
        (pow_le_pow_left₀ (by norm_num) h.large _)
      rw [show 55 = 5+50 by decide, pow_add]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log (by positivity) bound

/-- The two ranks of the ordered factorization count. -/
def rankBound (ξ T : ℝ) (r : ℕ) :=
  (maxBits T + 1)^(r*primeCut T) * r^(r*copyLimit ξ T)

theorem log_rank (h : MomentScale ξ T) (hr : OrderAt T Z n r) :
    log (rankBound ξ T r) ≤ 56 * ξ * (r*T) := by
  have ht : 0 < log T := log_pos (by linarith [h.large])
  have tr := h.time
  have rp := hr.pos
  have p := mul_le_mul_of_nonneg_right (Nat.floor_le (exp_pos (0.1*log T)).le)
    (by positivity : 0 ≤ 2*log T)
  have p1 := (mul_le_mul_of_nonneg_left (maxBits_bound h.toScale)
    (Nat.cast_nonneg (α := ℝ) (primeCut T))).trans (p.trans h.slow)
  have a := (le_div_iff₀ ht).mp (Nat.floor_le (by
    have := h.pos
    positivity : 0 ≤ ξ * T / log T))
  have a1 := mul_le_mul_of_nonneg_left hr.size (Nat.cast_nonneg (α := ℝ) (copyLimit ξ T))
  unfold copyLimit at a1
  rw [rankBound, Nat.cast_mul, log_mul (by positivity) (by positivity)]
  simp only [Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
  unfold copyLimit
  nlinarith only [mul_le_mul_of_nonneg_left p1 (Nat.cast_nonneg (α := ℝ) r),
    mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg (α := ℝ) r),
    mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) r)]

end

end Paper
end PierceResidues
