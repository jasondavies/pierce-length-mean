module

public import PierceClean

/-!
# A simultaneous exceptional-digit estimate for all entering denominators
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

def badDigit (N : ℕ) (ξ T : ℝ) (a : ℕ) :=
  ¬ regular ξ T a ∨ rho ξ*T < log (N.gcd a : ℝ)

def rare (N : ℕ) (J : Slot ξ T) (u : Finset ℕ) :=
  2 ≤ u.card ∨ ∃ a ∈ J.all, a ∈ u ∧ badDigit N ξ T a

def priceBad (N : ℕ) (J : Slot ξ T) :=
  ∑ a ∈ J.all with badDigit N ξ T a, 1/(a:ℝ)

def nu (ξ : ℝ) := gamma ξ/10

structure BinScale (N : ℕ) (ξ T : ℝ) : Prop extends OrderScale N ξ T where
  loss : ∀ s ⊆ Icc 1 ⌊exp T⌋₊,
    ∑ a ∈ s with rho ξ*T < log (Nat.gcd N a : ℝ), 1/(a:ℝ) ≤ growth T (-0.0005*rho ξ)
  spare : 10000*(1+T)^4 ≤ growth T (nu ξ)

theorem nu_pos (h : Tiny ξ) : 0 < nu ξ := div_pos h.gamma_pos (by norm_num)

theorem bin_eventually (hx : Tiny ξ) : ∀ᶠ N : ℕ in atTop, ∀ T,
    exp (0.04 * log (log N)) ≤ T → BinScale N ξ T := by
  have spare : ∀ᶠ T : ℝ in atTop, 10000*(1+T)^4 ≤ growth T (nu ξ) := by
    have hp : 0 < nu ξ / 10 := by have := nu_pos hx; positivity
    filter_upwards [eventually_ge_atTop 1,log_slow hp,slow_constant hp (log 160000)] with T ht hs hc
    have he : 1+T ≤ 2*T := by linarith
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) he 4)
      (by norm_num : (0:ℝ) ≤ 10000)) ?_
    rw [show (10000:ℝ)*(2*T)^4 = 160000*T^4 by ring,growth,
      ← log_le_iff_le_exp (by positivity),log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    linarith [mul_pos hp (by linarith : 0 < T)]
  obtain ⟨x,he⟩ := eventually_atTop.mp spare
  filter_upwards [order_eventually hx,fixed_budget hx.rho_pos,
    (scale_top (by norm_num : (0:ℝ) < 0.04)).eventually (eventually_ge_atTop x)] with N h h' h'' T ht
  exact ⟨h T ht,h' T ht,he T (h''.trans ht)⟩

theorem ordinary_empty (ξ T : ℝ) (m : ℕ) : ordinary ξ T m ∅ :=
  ⟨⟨by simp,by simp⟩,caps_empty _ _ _⟩

theorem ordinary_single (ξ T : ℝ) (m a : ℕ) :
    ordinary ξ T m {a} ↔ regular ξ T a ∧ log (m.gcd a) ≤ rho ξ*T := by
  simp [ordinary,simpleWord,caps_single]

theorem ordinary_rare (J : Slot ξ T) (hm : n ∣ N) (hu : u ∈ words J.Y J.R)
    (h : ¬ordinary ξ T n u) : rare N J u := by
  by_cases ht : 2 ≤ u.card
  · exact Or.inl ht
  have hp : 0 < u.card := by
    by_contra! e
    obtain rfl := card_eq_zero.mp (Nat.eq_zero_of_le_zero e)
    exact h (ordinary_empty ..)
  obtain ⟨a,rfl⟩ := card_eq_one.mp (show u.card = 1 by omega)
  have ha : a ∈ J.all := singleton_subset_iff.mp (mem_words.mp hu)
  refine Or.inr ⟨a,ha,mem_singleton_self _,?_⟩
  rw [ordinary_single] at h
  refine or_iff_not_imp_left.mpr fun hn => ?_
  exact lt_of_lt_of_le (lt_of_not_ge (fun x => h ⟨not_not.mp hn,x⟩))
    (log_dvd (Nat.gcd_pos_of_pos_right _ (J.positive ha)) (Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans hm) (Nat.gcd_dvd_right ..)))

namespace Tiling

variable (P : Tiling D ξ T A C)

theorem total_bad (s : BinScale N ξ T) :
    ∑ J ∈ P.bins, priceBad N J ≤ growth T (-4*gamma ξ) := by
  simp only [priceBad,sum_filter]
  rw [P.sum_bins,← sum_filter]
  have h0 : Ico A C ⊆ Icc 1 C := fun _ h =>
    mem_Icc.mpr ⟨P.pos.trans_le (mem_Ico.mp h).1,(mem_Ico.mp h).2.le⟩
  have h1 : Icc 1 C ⊆ Icc 1 ⌊exp T⌋₊ := Icc_subset_Icc le_rfl
    (Nat.le_floor ((log_le_iff_le_exp (Nat.cast_pos.mpr (P.pos.trans_le P.order))).mp P.top))
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ h0)
    (fun _ _ _ => by positivity)) ?_
  refine (sum_exclude (Icc 1 C) (fun a => ¬regular ξ T a)
    (fun a : ℕ => rho ξ*T < log (N.gcd a)) (badDigit N ξ T) (fun _ _ h => h)
    (fun a => 1/(a:ℝ)) (fun _ _ => by positivity)).trans ?_
  refine (add_le_add (s.discard _ (P.pos.trans_le P.order) P.top)
    (s.loss _ h1)).trans ?_
  exact s.add_growth (by linarith [s.gamma_le,s.rho_le,s.pos]) (by linarith [s.gamma_le,s.rho_pos])

end Tiling


end

end Paper
end PierceResidues
