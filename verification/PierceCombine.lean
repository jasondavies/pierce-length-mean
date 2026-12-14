module

public import PierceScales
public import PierceLocal

/-!
# From the two residue estimates to the unconditional comparison range

LocalEstimates makes the two remaining analytic assertions explicit.
The proof here includes the width selection, exceptional prefixes,
grid approximation, summation and restoration of all omitted mass.
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter

noncomputable section

variable {N D X n M : ℕ} {L S x c : ℝ}

/-- The initial application of Section 6.3. -/
def firstEst (N D : ℕ) (c : ℝ) : Prop :=
  ∀ (r n : ℕ), n ∣ N → 0.1*√(log N) ≤ log (↑(D^(20*r)) : ℝ) →
    log (↑(D^(20*r)) : ℝ) ≤ 0.102*√(log N) →
    residuePair N D n 1 (D^(19*r)) (D^(20*r)) (exp (-c*√(log N))) (exp (-c*√(log N)))

/-- Later pairs have a single whole cell before their junction. -/
def laterEst (N D : ℕ) (c : ℝ) : Prop :=
  ∀ (i m n : ℕ), n ∣ N →
    let T := log (↑(D^(i+1+m)) : ℝ)
    0.09*√(log N) ≤ T → T ≤ log N → 0.90*T ≤ log (↑(D^i) : ℝ) →
    32*log (log N) ≤ level D m →
    residuePair N D n (D^i) (D^(i+1)) (D^(i+1+m))
      (exp (-c*√(log N))) (exp (-0.033 * level D m))

def LocalEstimates : Prop :=
  ∃ D : ℕ, 2 ≤ D ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 0.0001 ∧
    ∀ᶠ N : ℕ in atTop, firstEst N D c ∧ laterEst N D c

def perStep (c L S x : ℝ) := 14 * (exp (-c*√L) + exp (-0.033*(32*S + L/(1000*x))))

def finalRate (c : ℝ) := min (c/10) 0.000001

theorem perStep_pos (c L S x : ℝ) : 0 < perStep c L S x := by unfold perStep; positivity

theorem finalRate_pos (hc : 0 < c) : 0 < finalRate c := lt_min (by positivity) (by norm_num)

namespace Room

variable (h : Room D L S x)
include h

theorem smallLoss (hc : c ≤ 0.0001) :
    exp (-0.005*L) ≤ exp (-c*√L) ∧ exp (-0.45*L) ≤ exp (-c*√L) ∧
    exp (-L/(1000*S)) ≤ exp (-c*√L) ∧ exp (-0.033 * (0.005*√L)) ≤ exp (-c*√L) := by
  have hs : 0 < S := by linarith [h.positive]
  have hl := h.limit
  have p := sqrt_nonneg L
  have b : √L ≤ L := by nlinarith [h.positive, sq_sqrt h.L_pos.le]
  have e := mul_le_mul_of_nonneg_right hc p
  have g : S*√L ≤ L := by nlinarith [mul_le_mul_of_nonneg_right hl p, sq_sqrt h.L_pos.le, h.L_pos]
  simp only [Real.exp_le_exp]
  refine ⟨by linarith, by linarith, ?_, by linarith⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right e hs.le]

theorem totalLoss (hc : 0 < c) (hc' : c ≤ 0.0001) (hs : S = log L)
    (hs' : S ≤ c/2 * √L) :
    L * (perStep c L S x + 2 * exp (-L/(1000*S))) ≤
      30 * exp (-finalRate c * (L/x)) := by
  have px := h.x_pos
  have hl := h.L_pos
  have p : 0 ≤ L/x := by positivity
  have a : L * exp (-c*√L) ≤ exp (-finalRate c * (L/x)) := by
    have le : finalRate c ≤ c/10 := min_le_left _ _
    conv_lhs => lhs; rw [← exp_log hl]
    rw [← exp_add, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right le p, mul_le_mul_of_nonneg_left h.ratio hc.le]
  have b : L * exp (-0.033*(32*S+L/(1000*x))) ≤ exp (-finalRate c * (L/x)) := by
    have le : finalRate c ≤ 0.000001 := min_le_right _ _
    conv_lhs => lhs; rw [← exp_log hl]
    rw [← exp_add, exp_le_exp, show L/(1000*x) = L/x/1000 by ring]
    linarith [mul_le_mul_of_nonneg_right le p, h.positive]
  have d := mul_le_mul_of_nonneg_left (h.smallLoss hc').2.2.1 hl.le
  unfold perStep
  linarith

end Room

namespace Schedule

variable (s : Schedule D X (log N) (log (log N)))

include s

theorem end_small {a : ℕ} (ha : 1 ≤ a) (hx : a ≤ X) :
    log a ≤ 0.001*log N :=
  (log_le_log (by positivity) (by exact_mod_cast hx)).trans s.room.small

theorem firstBound (hc : c ≤ 0.0001) (hn : 0 < n) (hd : n ∣ N)
    (he : 0.90*log N ≤ log n) (r : firstEst N D c) :
    pairBound N D n 1 (s.A 0) s.R (perStep c (log N) (log (log N)) (log X)) := by
  obtain ⟨a,b⟩ := s.first_order
  have h : residuePair N D n 1 (s.A 0) s.R (exp (-c*√(log N))) (exp (-c*√(log N))) := by
    simpa only [A, R, add_zero] using r s.r n hd s.first_scale.1 s.first_scale.2
  refine (h.bound hn le_rfl (s.posA _) a s.room.L_pos.le he
    (s.end_small ((s.posA _).trans a) b) s.product_first).mono ?_
  rw [s.width_first, perStep]
  obtain ⟨e,f,_,g⟩ := s.room.smallLoss hc
  have y := (exp_le_exp.mpr (mul_le_mul_of_nonpos_left s.rlo
    (by norm_num : (-0.033:ℝ) ≤ 0))).trans g
  linarith [exp_pos (-c*√(log N)), exp_pos (-0.033*(32*log (log N) + log N/(1000*log X)))]

theorem nextBound (hc : c ≤ 0.0001) (hn : 0 < n) (hd : n ∣ N)
    (he : 0.90*log N ≤ log n) (r : laterEst N D c) (i : ℕ) (hi : i < s.k) :
    pairBound N D n (s.A i) (s.A (i+1)) (s.C i)
      (perStep c (log N) (log (log N)) (log X)) := by
  obtain ⟨a,b,d⟩ := s.order i hi
  have hx := s.end_small ((s.posA _).trans b) d
  have h := r (19*s.r+i) s.m n hd (s.big_scale i) (by
    change log (s.C i) ≤ log N
    linarith [s.room.L_pos]) (s.close_scale i)
    (le_trans (le_add_of_nonneg_right (by
      have := s.room.x_pos
      have := s.room.L_pos
      positivity)) s.mlo)
  change residuePair N D n _ (D^(19*s.r+i+1)) _ _ _ at h
  rw [add_assoc (19*s.r) i 1] at h
  refine (h.bound hn (s.posA i) a b s.room.L_pos.le he hx (s.product_pair i hi)).mono ?_
  change exp _ + _ + 2*(_ + 3*exp (-0.033 * width (s.A (i+1)) (s.C i)) + _) ≤ _
  rw [s.width_pair, perStep]
  obtain ⟨e,f,_,_⟩ := s.room.smallLoss hc
  have y := exp_le_exp.mpr (mul_le_mul_of_nonpos_left s.mlo (by norm_num : (-0.033:ℝ) ≤ 0))
  linarith [exp_pos (-0.033*level D s.m), exp_pos (-c*√(log N))]


theorem terminalBound (hc : c ≤ 0.0001) (hn : 0 < n) (he : 0.90*log N ≤ log n) :
    lastBound N D n (s.A s.k) X (perStep c (log N) (log (log N)) (log X)) := by
  refine (last_interval N D hn (s.posA _) s.terminal s.room.L_pos.le he s.room.small
    s.product_final).mono ?_
  have x := s.mlo.trans s.width_final.1
  have w := width_nonneg (s.posA _) s.terminal
  have y := exp_le_exp.mpr (show -0.038 * width (s.A s.k) X ≤
    -0.033 * (32*log (log N)+log N/(1000*log X)) by linarith)
  rw [perStep]
  linarith [(s.room.smallLoss hc).2.1, exp_pos (-0.038 * width (s.A s.k) X),
    exp_pos (-c*√(log N))]

theorem interior (hn : 0 < N) (hr : cutoffRange N X) (hc : 0 < c) (hc' : c ≤ 0.0001)
    (hs' : log (log N) ≤ c/2 * √(log N)) (hm : M ∣ N) (he : 0.99*log N ≤ log M)
    (r : firstEst N D c) (r' : laterEst N D c) :
    interiorLaw N M D X (30*exp (-finalRate c * (log N/log X))) := by
  have mp := Nat.pos_of_dvd_of_pos hm hn
  let P (m : ℕ) := 0.90 * log N ≤ log m
  let Y : ℕ → ℕ
    | 0 => 1
    | i+1 => s.A i
  let C : ℕ → ℕ
    | 0 => s.R
    | i+1 => s.C i
  let E := perStep c (log N) (log (log N)) (log X)
  let δ := exp (-log N / (1000*log (log N)))
  have pos (j : ℕ) : 1 ≤ Y j := by
    cases j with
    | zero => exact le_rfl
    | succ i => exact s.posA i
  have lt (j : ℕ) (hj : j ≤ s.k+1) : Y j ≤ X := by
    cases j with
    | zero => exact (show 1 ≤ X by have := hr.1; omega)
    | succ i => exact (Nat.pow_le_pow_right s.posD
        (by omega : 19*s.r+i ≤ 19*s.r+s.k)).trans s.terminal
  have hp : 0 < E := perStep_pos _ _ _ _
  have hd : 0 < δ := exp_pos _
  have a := s.room.positive
  have k := s.room.size
  have b : segment N D M (Y 0) X (∑ _ ∈ range (s.k+1+1), (E + 2*δ)) := by
    apply segment_chain mp P (s.k+1) Y C (fun _ => E) (fun _ => hp.le) (fun j _ => pos j)
      s.terminal
    · intro j hj
      cases j with
      | zero => exact ⟨s.posA _, s.first_order⟩
      | succ i => exact s.order i (Nat.lt_of_succ_lt_succ hj)
    · intro j hj m md ml
      have d := md.trans hm
      have mh := Nat.pos_of_dvd_of_pos d hn
      cases j with
      | zero => exact s.firstBound hc' mh d ml r
      | succ i => exact s.nextBound hc' mh d ml r' i (Nat.lt_of_succ_lt_succ hj)
    · intro m md ml
      exact s.terminalBound hc' (Nat.pos_of_dvd_of_pos md mp) ml
    · intro j hj
      exact prefix_loss hn mp hm he (by linarith) (by linarith) k (pos j) (lt j hj) hr
  apply segment_start
  refine b.mono (le_trans ?_ (s.room.totalLoss hc hc' rfl hs'))
  rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add_one, Nat.cast_add_one]
  exact mul_le_mul_of_nonneg_right (by linarith [s.count_bound]) (by positivity)

end Schedule

theorem large_of_local (p : LocalEstimates) : LargeComparison := by
  obtain ⟨D,hD,c,hc,hc',h⟩ := p
  refine ⟨D,hD,finalRate c,60,finalRate_pos hc,by norm_num,?_⟩
  filter_upwards [h, room_eventually hD, eventually_gt_atTop 0, sqrt_log_large (2/c)]
    with N a b hn hs X hr hx
  obtain ⟨s⟩ := schedule_exists (b X hr hx) hr.1
  rw [div_mul_eq_mul_div, div_le_iff₀ hc] at hs
  have hs' : log (log N) ≤ c/2 * √(log N) := by linarith
  have px : 1 ≤ X := by have := hr.1; omega
  constructor
  · intro M hm he
    have g := (s.interior hn hr hc hc' hs' hm he a.1 a.2).restore
      (Nat.pos_of_dvd_of_pos hm hn) px
    rw [← mul_assoc, show (2:ℝ)*30 = 60 by norm_num] at g
    exact g
  · have g := (s.interior hn hr hc hc' hs' (dvd_refl N)
      (by linarith [log_natCast_nonneg N]) a.1 a.2).terminate hn px
    exact g.trans (mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le)

theorem comparison_of_local (p : LocalEstimates) : Comparison :=
  comparison_of_large (large_of_local p)

theorem main_of_local (p : LocalEstimates) : Main :=
  main_of_comparison (comparison_of_local p)

end

end Paper
end PierceResidues
