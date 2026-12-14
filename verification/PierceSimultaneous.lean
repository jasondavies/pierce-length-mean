module

public import PierceCellTail

/-!
# One coupling for all smaller cutoffs
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


variable {s : Finset ℕ} {E z k L S c b K : ℝ} {H : ℕ → Finset ℕ → ℝ} {m Z : ℕ}

def misses (N D X : ℕ) (k : ℝ) (m : ℕ) (u : Finset ℕ) :=
  mismatch N D X m u ∨ ∃ Z ∈ Icc 2 X, k < |((digits N Z m).card:ℝ) - tally Z u|

theorem GridCoupling.simultaneous (h : GridCoupling N X s H)
    (hd : 2 ≤ D) (hx : 1 ≤ X) (hz : 1 ≤ z)
    (he : eventMass s (words 1 X) H (mismatch N D X) ≤ E) (k : ℝ) :
    eventMass s (words 1 X) H (misses N D X k) ≤
      E + (2*log X+1)*exp ((z-1)*log D-k*log z) := by
  have h0 := h.2
  have h1 : eventMass s (words 1 X) H (fun _ u => overflow D X k u) ≤
      (2*log X+1)*exp ((z-1)*log D-k*log z) := by
    rw [h0.right_event]
    exact (prob_eq 1 X (overflow D X k)).ge.trans (overflow_bound hd hx hz k)
  refine le_trans (h0.mono ?_) ((h0.union _ _).trans (add_le_add he h1))
  intro m hm u hu hh
  by_cases he' : mismatch N D X m u
  · exact Or.inl he'
  obtain ⟨Z,hz,hl⟩ := hh.resolve_left he'
  have hn := (mem_Icc.mp (h.1.sub hm)).2
  obtain ⟨hp,hq⟩ := mem_Icc.mp hz
  rw [← tally_grid hn (by omega) hq] at hl
  have hf : hist D (digits N X m) = hist D u := congrArg Prod.fst
    (show record N D (digits N X m) = record N D u from not_not.mp he')
  exact Or.inr ⟨Nat.log D Z,mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hq)),
    hl.trans_le (same_histogram hf Z)⟩

def simultaneousSize (b S : ℝ) := (2*(b+3)) * (S / log S)

theorem simultaneous_width (hL : 3 ≤ L) (hS : S = log L) (hs : 1 ≤ S)
    (hD : log D ≤ √S) (hx : log X ≤ L) (b : ℝ) :
    (2*log X+1)*exp ((√S-1)*log D - simultaneousSize b S * log (√S)) ≤ exp (-b*S) := by
  have h1 : 2*log X+1 ≤ exp (2*S) := by
    rw [two_mul S,exp_add,hS,exp_log (by linarith)]
    nlinarith
  have h2 : (√S-1)*log D ≤ S := by
    have hp := log_natCast_nonneg D
    nlinarith [mul_le_mul_of_nonneg_left hD (sqrt_nonneg S),sq_sqrt (by linarith : 0 ≤ S)]
  have h3 : 1 < S := by
    rw [hS,lt_log_iff_exp_lt (by linarith)]
    linarith [exp_one_lt_d9]
  have h4 : simultaneousSize b S * log (√S) = (b+3)*S := by
    rw [simultaneousSize,log_sqrt (by linarith)]
    have := log_pos h3
    field_simp
  refine le_trans (mul_le_mul_of_nonneg_right h1 (exp_pos _).le) ?_
  rw [← exp_add,exp_le_exp,h4]
  linarith

theorem small_width {x : ℝ} (hL : 0 < L) (hs : 1 ≤ S) (_hc : 0 < c)
    (hb : 0 < b) (hx : 0 < x) (hu : x ≤ min (1/96) (c/b) * (L / S)) :
    x ≤ L / (96*S) ∧ x ≤ L ∧ exp (-c*(L/x)) ≤ exp (-b*S) := by
  have hp : 0 < S := by linarith
  have h1 := hu.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (div_pos hL hp).le)
  have h2 := hu.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (div_pos hL hp).le)
  have h3 : x ≤ L/(96*S) := by convert h1 using 1; ring
  refine ⟨h3,h3.trans (div_le_self hL.le (by linarith)),?_⟩
  rw [exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff,← mul_div_assoc,le_div_iff₀ hx]
  rw [div_mul_div_comm,le_div_iff₀ (by positivity)] at h2
  linarith

/-- The simultaneous comparison in Section 1.1. The rows and columns
of H are the uniform rational law and the independent digit law. -/
def Simultaneous : Prop :=
  ∃ D : ℕ, 2 ≤ D ∧ ∀ b : ℝ, 0 < b → ∃ d K : ℝ, 0 < d ∧ 0 < K ∧
    ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, 2 ≤ X → log X ≤ d*(log N / log (log N)) →
    ∀ s, Grid N s → ∃ H, GridCoupling N X s H ∧
      eventMass s (words 1 X) H (misses N D X (simultaneousSize b (log (log N)))) ≤
        K * (log N) ^ (-b)

theorem simultaneous : Simultaneous := by
  obtain ⟨D,hd,c,C,hc,hC,he⟩ := comparison
  refine ⟨D,hd,fun b hb => ⟨min (1/96) (c/b),C+1,by positivity,by positivity,?_⟩⟩
  filter_upwards [he,eventually_ge_atTop 1,logN_top.eventually (eventually_ge_atTop 3),
    loglogN_top.eventually (eventually_ge_atTop 1),
    (tendsto_sqrt_atTop.comp loglogN_top).eventually (eventually_ge_atTop (log D))]
    with N h hn hl hs hD X hx hu s hgrid
  have hL : 0 < log N := by linarith
  obtain ⟨ha,hx',hm⟩ := small_width hL hs hc hb (by linarith [cutoff_log hx] : 0 < log X) hu
  have hx1 : 1 ≤ X := by omega
  obtain ⟨H,hH,hp⟩ := match_grid hgrid hn hx1 ((h X ⟨hx,ha⟩).1 _ hgrid).1
  have hq := (show 1 ≤ √(log (log N)) by simpa using sqrt_le_sqrt hs)
  refine ⟨H,hH,(hH.simultaneous hd hx1 hq hp _).trans ?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left hm hC.le)
    (simultaneous_width hl rfl hs hD hx' b)).trans ?_
  rw [Real.rpow_def_of_pos hL,add_mul,one_mul,mul_comm (log (log N))]


end

end Paper
end PierceResidues
