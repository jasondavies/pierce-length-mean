module

public import PierceCounts

/-!
# A choice of powers for the overlapping intervals

Each local comparison removes its own restrictions. The endpoints C
therefore need not be monotone. After the initial comparison the junction
advances one cell at a time with the same number of cells to its right.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter

noncomputable section

variable {N D X : ℕ} {L S x : ℝ}

def level (D i : ℕ) : ℝ := i * log D

theorem level_eq (D i : ℕ) : log (↑(D^i) : ℝ) = level D i := by
  rw [Nat.cast_pow, Real.log_pow]
  rfl

theorem level_add (D i j : ℕ) : level D (i+j) = level D i + level D j := by
  simp only [level, Nat.cast_add, add_mul]

theorem level_succ (D i : ℕ) : level D (i+1) = level D i + log D := by
  rw [level_add]; simp [level]

theorem level_mul (D i j : ℕ) : level D (i*j) = i * level D j := by
  simp only [level, Nat.cast_mul, mul_assoc]

theorem level_mono {i j : ℕ} (h : i ≤ j) (D : ℕ) : level D i ≤ level D j :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (log_natCast_nonneg D)

theorem level_width (D i j : ℕ) :
    width (D^i) (D^(i+j)) = level D j := by
  rw [width, level_eq, level_eq, level_add, add_sub_cancel_left]

theorem level_round (hd : 2 ≤ D) {t : ℝ} (ht : 0 ≤ t) :
    ∃ i : ℕ, t ≤ level D i ∧ level D i < t + log D := by
  have p : 0 < log D := by linarith [cutoff_log hd]
  refine ⟨⌈t / log D⌉₊, (div_le_iff₀ p).mp (Nat.le_ceil _), ?_⟩
  have b := (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
    (div_nonneg ht p.le)) p)
  rwa [add_mul, one_mul, div_mul_cancel₀ _ p.ne'] at b

theorem level_cutoff (hd : 2 ≤ D) (hx : 1 ≤ X) :
    level D (Nat.log D X) ≤ log X ∧ log X < level D (Nat.log D X) + log D := by
  have hd' : 0 < D := by omega
  rw [← level_succ, ← level_eq, ← level_eq]
  exact ⟨log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self D (show X ≠ 0 by omega)), log_lt_log (by positivity) (by exact_mod_cast Nat.lt_pow_succ_log_self hd X)⟩

structure Room (D : ℕ) (L S x : ℝ) : Prop where
  base : 2 ≤ D
  cells : 100 * log D ≤ S
  positive : 1000 ≤ S
  limit : 1000000 * S ≤ √L
  size : 1000 * S ≤ L
  lo : √L ≤ 5*x
  hi : x * (96*S) ≤ L

theorem sqrt_log_large (c : ℝ) : ∀ᶠ N : ℕ in atTop, c*log (log N) ≤ √(log N) := by
  filter_upwards [loglogN_top.eventually (exp_absorb (by norm_num : (0:ℝ) < 1/2) c),
    logN_top.eventually (eventually_gt_atTop 0)] with N h hl
  have e : exp (1/2 * log (log N)) = √(log N) := by
    rw [← Real.log_injOn_pos.eq_iff (exp_pos _) (sqrt_pos_of_pos hl), log_exp, log_sqrt hl.le]
    ring
  exact h.trans_eq e

theorem room_eventually (hd : 2 ≤ D) :
    ∀ᶠ N : ℕ in atTop, ∀ X, cutoffRange N X → log N < 17 * log (X:ℝ)^2 →
      Room D (log N) (log (log N)) (log X) := by
  filter_upwards [loglogN_top.eventually (eventually_ge_atTop (100*log D)),
    loglogN_top.eventually (eventually_ge_atTop 1000), sqrt_log_large 1000000,
    logN_top.eventually (log_slow (by norm_num : (0:ℝ) < 1/1000))]
    with N hb hs hl hk X hx h
  refine ⟨hd, hb, hs, hl, by linarith, ?_, (le_div_iff₀ (by positivity)).mp hx.2⟩
  rw [sqrt_le_iff]
  exact ⟨by linarith [log_natCast_nonneg X], by nlinarith [sq_nonneg (log X)]⟩

namespace Room
variable (h : Room D L S x)
include h

theorem L_pos : 0 < L := by linarith [h.positive, h.size]

theorem x_pos : 0 < x := by linarith [h.lo, Real.sqrt_pos_of_pos h.L_pos]

theorem small : x ≤ 0.001*L := by nlinarith [h.hi, h.x_pos, h.positive]

theorem ratio : L/x ≤ 5*√L := by
  rw [div_le_iff₀ h.x_pos]
  nlinarith [mul_le_mul_of_nonneg_left h.lo (sqrt_nonneg L), sq_sqrt h.L_pos.le]

theorem gap_small : 32*S + L/(1000*x) + 2 * log D ≤ 0.0051*√L := by
  rw [show L/(1000*x) = L/x/1000 by ring]
  linarith [h.ratio, h.limit, h.cells, h.positive]


theorem gap_product : 1.30 * (32*S + L/(1000*x) + 2 * log D) * x ≤ 0.44*L := by
  have hx := h.x_pos
  have a : L/(1000*x) * x = L/1000 := by field_simp
  linarith [h.hi, mul_le_mul_of_nonneg_right h.cells hx.le, h.L_pos]

end Room

/-- The initial comparison goes from 1 through D^(19r) to D^(20r).
All later comparisons have m whole cells after the junction. -/
structure Schedule (D X : ℕ) (L S : ℝ) where
  room : Room D L S (log X)
  hx : 2 ≤ X
  r : ℕ
  m : ℕ
  k : ℕ
  rlo : 0.005*√L ≤ level D r
  rhi : level D r ≤ 0.0051*√L
  mlo : 32*S + L/(1000 * log X) ≤ level D m
  mhi : level D m ≤ 32*S + L/(1000 * log X) + log D
  finish : 19*r + k + m = Nat.log D X

theorem schedule_exists (h : Room D L S (log X)) (hx : 2 ≤ X) :
    Nonempty (Schedule D X L S) := by
  obtain ⟨r,lr,hr⟩ := level_round h.base (show 0 ≤ 0.005*√L by positivity)
  have hl := h.L_pos
  have hs := h.positive
  have px := h.x_pos
  obtain ⟨m,lm,hm⟩ := level_round h.base (show 0 ≤ 32*S + L/(1000 * log X) by positivity)
  have hr' : level D r ≤ 0.0051*√L := by linarith [h.cells, h.limit]
  have b : level D (19*r+m) ≤ level D (Nat.log D X) := by
    rw [level_add, level_mul]
    norm_num
    linarith [(level_cutoff h.base (by omega : 1 ≤ X)).2, h.lo, h.gap_small,
      sqrt_pos_of_pos hl]
  have pow : 19*r+m ≤ Nat.log D X := by
    have p : 0 < log D := by linarith [cutoff_log h.base]
    exact_mod_cast (mul_le_mul_iff_left₀ p).mp b
  exact ⟨⟨h, hx, r, m, Nat.log D X - (19*r+m), lr, hr', lm, hm.le, by omega⟩⟩

namespace Schedule

variable (s : Schedule D X L S)

def A (i : ℕ) := D^(19*s.r + i)
def R := D^(20*s.r)
def C (i : ℕ) := D^(19*s.r + i + 1 + s.m)

include s

theorem posD : 0 < D := by have := s.room.base; omega
theorem posA (i : ℕ) : 1 ≤ s.A i := Nat.one_le_pow _ D s.posD

theorem first_order : s.A 0 ≤ s.R ∧ s.R ≤ X := by
  have hl := s.room.L_pos
  refine ⟨Nat.pow_le_pow_right s.posD (by omega), ?_⟩
  have px := s.hx
  have pd := s.posD
  rw [← Nat.cast_le (α := ℝ), ← Real.log_le_log_iff (by unfold R; positivity) (by positivity),
    R, level_eq, level_mul]
  norm_num
  linarith [s.rhi, s.room.lo, sqrt_pos_of_pos hl]

theorem order (i : ℕ) (hi : i < s.k) :
    s.A i ≤ s.A (i+1) ∧ s.A (i+1) ≤ s.C i ∧ s.C i ≤ X := by
  have hx := s.hx
  have hk := s.finish
  exact ⟨Nat.pow_le_pow_right s.posD (by omega), Nat.pow_le_pow_right s.posD (by omega),
    (Nat.pow_le_pow_right s.posD (by omega : 19*s.r+i+1+s.m ≤ Nat.log D X)).trans
      (Nat.pow_log_le_self D (by omega))⟩

theorem terminal : s.A s.k ≤ X := by
  have hx := s.hx
  have hk := s.finish
  exact (Nat.pow_le_pow_right s.posD (by omega : 19*s.r+s.k ≤ Nat.log D X)).trans
    (Nat.pow_log_le_self D (by omega))

theorem width_first : width (s.A 0) s.R = level D s.r := by
  rw [A, R, Nat.add_zero, show 20*s.r = 19*s.r+s.r by omega, level_width]

theorem width_pair (i : ℕ) : width (s.A (i+1)) (s.C i) = level D s.m := by
  rw [A, C, ← add_assoc, level_width]

theorem width_total (i : ℕ) : width (s.A i) (s.C i) = level D s.m + log D := by
  rw [A, C, add_assoc (19*s.r+i), add_comm 1 s.m, level_width, level_succ]

theorem width_final : level D s.m ≤ width (s.A s.k) X ∧
    width (s.A s.k) X ≤ level D s.m + log D := by
  have b := level_cutoff s.room.base (by have := s.hx; omega : 1 ≤ X)
  rw [← s.finish, level_add] at b
  rw [width, A, level_eq]
  constructor <;> linarith


theorem product_first : 1.30 * width 1 s.R * log s.R ≤ 0.44*L := by
  rw [width, Nat.cast_one, log_one, sub_zero, R, level_eq, level_mul]
  norm_num
  have hp : 0 ≤ level D s.r := mul_nonneg (by positivity) (log_natCast_nonneg _)
  have e := pow_le_pow_left₀ hp s.rhi 2
  rw [mul_pow, sq_sqrt s.room.L_pos.le] at e
  nlinarith [s.room.L_pos]

theorem product_at {B Y : ℕ} (hp : 1 ≤ B) (h : B ≤ Y)
    (h' : Y ≤ X) (hw : width B Y ≤ level D s.m + log D) :
    1.30 * width B Y * log Y ≤ 0.44*L := by
  have hh := width_nonneg hp h
  refine le_trans ?_ s.room.gap_product
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [s.mhi]) (by norm_num))
    (Real.log_le_log (by have := hp.trans h; positivity) (by exact_mod_cast h'))
    (log_natCast_nonneg _) (by linarith [s.mhi])

theorem product_pair (i : ℕ) (hi : i < s.k) :
    1.30 * width (s.A i) (s.C i) * log (s.C i) ≤ 0.44*L := by
  obtain ⟨a,b,c⟩ := s.order i hi
  exact s.product_at (s.posA _) (a.trans b) c (s.width_total i).le

theorem product_final :
    1.30 * width (s.A s.k) X * log X ≤ 0.44*L :=
  s.product_at (s.posA _) s.terminal le_rfl s.width_final.2

theorem big_scale (i : ℕ) : 0.09*√L ≤ log (s.C i) := by
  rw [C, level_eq]
  have b := level_mono (by omega : 19*s.r ≤ 19*s.r+i+1+s.m) D
  rw [level_mul] at b
  norm_num at b
  linarith [s.rlo, sqrt_nonneg L]

theorem close_scale (i : ℕ) : 0.90*log (s.C i) ≤ log (s.A i) := by
  have b := s.width_total i
  unfold width at b
  linarith [s.big_scale i, s.mhi, s.room.gap_small, sqrt_nonneg L]

theorem first_scale : 0.1*√L ≤ log s.R ∧ log s.R ≤ 0.102*√L := by
  rw [R, level_eq, level_mul]
  norm_num
  constructor <;> linarith [s.rlo, s.rhi]

theorem first_length : level D s.r * 20 = log s.R := by
  rw [R, level_eq, level_mul]
  norm_num
  ring

theorem count_bound : (s.k:ℝ) + 2 ≤ L := by
  have h := s.room
  have b := level_mono (by have := s.finish; omega : s.k ≤ Nat.log D X) D
  have e := b.trans (level_cutoff h.base (by have := s.hx; omega : 1 ≤ X)).1
  unfold level at e
  linarith [h.positive, h.size, h.small, mul_le_mul_of_nonneg_left (cutoff_log h.base)
    (Nat.cast_nonneg (α := ℝ) s.k)]

end Schedule

end

end Paper
end PierceResidues
