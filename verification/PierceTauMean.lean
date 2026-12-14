module

public import PierceOneRange

/-!
# A single cost for the divisor product and count at the bottom scale
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


theorem tau_sum_start (hR : 1 ≤ R) :
    ∑ d ∈ Ico 1 R, tau d / d ≤ (1 + log R)^2 := by
  let s := (Ico 1 R).sigma (fun d => d.divisors)
  let e (x : Σ _ : ℕ, ℕ) := (x.2,x.1/x.2)
  have dmem {x : Σ _ : ℕ, ℕ} (h : x ∈ s) : x.2 ∣ x.1 :=
    Nat.dvd_of_mem_divisors (mem_sigma.mp h).2
  have inv (x : Σ _ : ℕ, ℕ) (h : x ∈ s) : (e x).1*(e x).2 = x.1 :=
    Nat.mul_div_cancel' (dmem h)
  have inj : Set.InjOn e ↑s := by
    rintro ⟨a,b⟩ h ⟨c,d⟩ k eq
    have h1 := (inv _ h).symm.trans ((congrArg (fun x : ℕ × ℕ => x.1*x.2) eq).trans (inv _ k))
    have h2 : b = d := congrArg Prod.fst eq
    change a = c at h1
    subst c d
    rfl
  have hs : s.image e ⊆ Icc 1 R ×ˢ Icc 1 R := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨ha,hb⟩ := mem_Ico.mp (mem_sigma.mp hx).1
    have ha' : 0 < (e x).1*(e x).2 := (inv x hx).symm ▸ ha
    have h1 := Nat.pos_of_mul_pos_left ha'
    have h2 := Nat.pos_of_mul_pos_right ha'
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨h2,(Nat.le_mul_of_pos_right _ h1).trans
      ((inv x hx).le.trans hb.le)⟩,mem_Icc.mpr ⟨h1,(Nat.le_mul_of_pos_left _ h2).trans
      ((inv x hx).le.trans hb.le)⟩⟩
  refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (harmonic_initial hR) 2)
  have he : ∑ d ∈ Ico 1 R, tau d / d = ∑ x ∈ s, 1/(x.1:ℝ) := by
    rw [sum_sigma]
    simp [tau,nsmul_eq_mul,div_eq_mul_inv]
  rw [he,sq,sum_mul_sum,← sum_product']
  refine sum_le_sum_of_injOn e inj hs ?_ (fun _ _ _ => by positivity)
  intro x hx
  rw [div_mul_div_comm,one_mul,← Nat.cast_mul,inv x hx]

def baseFee (R : ℕ) := 2 * (1 + log R)^3

def seedCost (R : ℕ) : Toll := fun _ u => log ((∏ a ∈ u, tau a) * baseFee R ^ u.card)

theorem baseFee_large (R : ℕ) : 1 ≤ baseFee R := by
  have h := one_le_pow₀ (show 1 ≤ 1+log R by linarith [log_natCast_nonneg R]) (n := 3)
  unfold baseFee
  linarith

theorem bottom_weight (hu : u ∈ words 1 R) :
    1 ≤ ∏ a ∈ u, tau a :=
  one_le_prod₀ (fun _ h => tau_one_le (mem_Ico.mp (mem_words.mp hu h)).1)

theorem bottom_expense (hR : 1 ≤ R) (hn : M ≤ 1) (n : ℕ) :
    expense M n 1 R (seedCost R) ≤ exp (2*(1+log R)^5) := by
  let f (a : ℕ) := tau a * baseFee R
  have hp (a : ℕ) (h : a ∈ Ico 1 R) : 1 ≤ f a :=
    one_le_mul_of_one_le_of_one_le (tau_one_le (mem_Ico.mp h).1) (baseFee_large R)
  refine le_trans (b := ∑ u ∈ words 1 R, mass 1 R u * ∏ a ∈ u, f a) ?_
    ((moment_product le_rfl hR f hp).trans (exp_le_exp.mpr ?_))
  · refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (mass_nonneg ..)
    have h1 := one_le_mul_of_one_le_of_one_le (bottom_weight hu)
      (one_le_pow₀ (baseFee_large R) (n := u.card))
    unfold f seedCost
    rw [prod_mul_distrib,prod_const,← le_log_iff_exp_le (lt_of_lt_of_le zero_lt_one h1)]
    exact mul_le_of_le_one_left (log_nonneg h1) hn
  · have h0 : 0 ≤ baseFee R := by linarith [baseFee_large R]
    have h := mul_le_mul_of_nonneg_right (tau_sum_start hR) h0
    rw [sum_mul,show (1 + log R)^2 * baseFee R = 2*(1 + log R)^5 by unfold baseFee; ring] at h
    refine le_trans (sum_le_sum fun a _ => ?_) h
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (Nat.cast_nonneg _)


end

end Paper
end PierceResidues
