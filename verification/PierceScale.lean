module

public import PierceRouted

/-!
# A common scale for estimating digit operators
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {ξ T c b : ℝ} {B a d m X : ℕ}

/-- Exponential factors on the logarithmic scale T. -/
def growth (T c : ℝ) := exp (c*T)

theorem growth_pos (T c : ℝ) : 0 < growth T c := exp_pos _

theorem growth_le (ht : 0 < T) : growth T b ≤ growth T c ↔ b ≤ c := by
  rw [growth, growth, exp_le_exp, mul_le_mul_iff_left₀ ht]

theorem growth_mul (T b c : ℝ) : growth T b * growth T c = growth T (b+c) := by
  rw [growth, growth, growth, ← exp_add, add_mul]

theorem growth_div (T b c : ℝ) : growth T b / growth T c = growth T (b-c) := by
  rw [growth, growth, growth, ← exp_sub, sub_mul]

theorem growth_pow (T b : ℝ) (k : ℕ) : growth T b ^ k = growth T (k*b) := by
  rw [growth, growth, ← exp_nat_mul, mul_assoc]

theorem growth_sqrt (T c : ℝ) : √(growth T c) = growth T (c/2) := by
  rw [Real.sqrt_eq_iff_eq_sq (growth_pos ..).le (growth_pos ..).le, growth_pow]
  congr 1
  push_cast
  ring

theorem growth_one (ht : 0 ≤ T) (hc : 0 ≤ c) : 1 ≤ growth T c :=
  one_le_exp_iff.mpr (mul_nonneg hc ht)

theorem growth_log (T c : ℝ) : log (growth T c) = c*T := log_exp _

theorem log_growth (ha : 0 < a) : (a:ℝ) ≤ growth T c ↔ log a ≤ c*T :=
  (log_le_iff_le_exp (by positivity)).symm

theorem growth_lower (ha : 0 < a) : growth T c ≤ (a:ℝ) ↔ c*T ≤ log a :=
  (le_log_iff_exp_le (by positivity)).symm

theorem growth_inv (T c : ℝ) : (growth T c)⁻¹ = growth T (-c) := by
  rw [growth, growth, ← exp_neg, neg_mul]

theorem growth_zero (T : ℝ) : growth T 0 = 1 := by simp [growth]

def gamma (ξ : ℝ) := ξ^3
def rho (ξ : ℝ) := ξ^2

structure Tiny (ξ : ℝ) : Prop where
  pos : 0 < ξ
  small : ξ ≤ 0.000000000000001

theorem Tiny.gamma_pos (h : Tiny ξ) : 0 < gamma ξ := pow_pos h.pos _
theorem Tiny.rho_pos (h : Tiny ξ) : 0 < rho ξ := pow_pos h.pos _

theorem Tiny.rho_le (h : Tiny ξ) : rho ξ ≤ 0.000000000000001 * ξ := by
  rw [rho, sq]
  exact mul_le_mul_of_nonneg_right h.small h.pos.le

theorem Tiny.gamma_le (h : Tiny ξ) : gamma ξ ≤ 0.000000000000001 * rho ξ := by
  rw [gamma, rho, pow_succ']
  exact mul_le_mul_of_nonneg_right h.small (sq_nonneg ξ)

theorem Tiny.sizes (h : Tiny ξ) : gamma ξ ≤ rho ξ ∧ rho ξ ≤ ξ := by
  constructor
  · linarith [h.gamma_le,h.rho_pos]
  · linarith [h.rho_le,h.pos]

/-- The factors coming from the harmonic sum, τ and φ are all smaller
than a single reciprocal bin width. -/
structure Scale (ξ T : ℝ) : Prop extends Tiny ξ where
  large : 100 ≤ T
  room : 100 * log T ≤ gamma ξ*T
  primes : ∀ d : ℕ, 0 < d → log d ≤ T^50 →
      ((d.divisors.filter (eligible ξ T)).card:ℝ) ≤ growth T (54*ξ)
  tau : ∀ a : ℕ, 0 < a → log a ≤ 10*T →
      Paper.tau a ≤ growth T (gamma ξ)
  phi : ∀ d : ℕ, 0 < d → log d ≤ T^50 →
      (d:ℝ) / d.totient ≤ growth T (gamma ξ)
  discard : ∀ X : ℕ, 0 < X → log X ≤ T →
    ∑ a ∈ Icc 1 X with ¬regular ξ T a, 1 / (a:ℝ) ≤ growth T (-0.02*ξ)
  cheap : 100000 * T ≤ growth T (gamma ξ)

theorem uniform_tau (hc : 0 < c) : ∀ᶠ T : ℝ in atTop, ∀ a : ℕ,
    0 < a → log a ≤ 10*T → tau a ≤ growth T c := by
  obtain ⟨x,hx⟩ := eventually_atTop.mp (eventually_log_tau _ (show 0 < c/10 by positivity))
  filter_upwards [eventually_ge_atTop 1, exp_absorb hc (x:ℝ)] with T ht h a ha hl
  by_cases h1 : x ≤ a
  · rw [growth, ← log_le_iff_le_exp (tau_pos ha)]
    exact (hx a h1).trans (by nlinarith)
  · have hm : tau a ≤ (a:ℝ) := by
      have sub : a.divisors ⊆ Icc 1 a := fun d hd => mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd ha (Nat.dvd_of_mem_divisors hd)⟩
      exact Nat.cast_le.mpr (by simpa using card_le_card sub)
    exact hm.trans ((Nat.cast_le.mpr (le_of_not_ge h1)).trans
      ((le_mul_of_one_le_right (by positivity) ht).trans h))

theorem uniform_phi (ht : 100 ≤ T) (hd : 0 < d) (hl : log d ≤ T^50) :
    (d:ℝ) / d.totient ≤ 100000 * T := by
  refine (totient_harmonic hd).trans ?_
  by_cases hp : 1 ≤ log d
  · have he := log_le_log (by linarith : 0 < log d) hl
    rw [log_pow] at he
    norm_num at he
    linarith [harmonic_bound hd hp,log_le_sub_one_of_pos (by linarith : 0 < T)]
  · have h : d.divisors ⊆ Icc 1 d := fun _ hm => mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hm, Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hm)⟩
    have hh : harmonic d ≤ 1 + log d :=
      (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)).trans (harmonic_initial hd)
    linarith

theorem scale_eventually (hx : Tiny ξ) : ∀ᶠ T : ℝ in atTop, Scale ξ T := by
  filter_upwards [eventually_ge_atTop 100, power_log hx.gamma_pos 100, eligible_cost hx.pos,
    uniform_tau hx.gamma_pos, regular_cost hx.pos (by linarith [hx.small]),
    exp_absorb hx.gamma_pos 100000] with T ht h hp hu hr he
  exact ⟨hx,ht,h,hp,hu,fun _ hd hl => (uniform_phi ht hd hl).trans he,hr,he⟩

theorem Scale.time (h : Scale ξ T) : 0 < T := by linarith [h.large]

theorem Scale.small_loss (h : Scale ξ T) : 1 + T ≤ growth T (gamma ξ) :=
  le_trans (by linarith [h.large]) h.cheap

theorem Scale.big (h : Scale ξ T) : 10*T ≤ T^50 := by
  have hh : T^2 ≤ T^50 := pow_le_pow_right₀ (by linarith [h.large]) (by decide)
  nlinarith [h.large]

theorem Scale.mono (_h : Scale ξ T) (hb : log B ≤ T^50) (hd : 0 < d) (he : d ≤ B) :
    log d ≤ T^50 :=
  (log_le_log (by positivity) (by exact_mod_cast he : (d:ℝ) ≤ B)).trans hb

end

end Paper
end PierceResidues
