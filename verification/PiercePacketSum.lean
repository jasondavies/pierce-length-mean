module

public import PiercePacket

/-!
# Summing blocks of a bin operator
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {B a d m g : ℕ} {T ξ : ℝ} {s : Finset ℕ}

/-- Changing from the output conductor d to the input m and a divisor
of a. This is used only for a single step. -/
theorem sum_source (ha : 0 < a) (B : ℕ) (F : ℕ → ℝ) (hF : ∀ m, 0 ≤ F m) :
    ∑ d ∈ Icc 1 B, F (source a d) ≤ tau a * ∑ m ∈ Icc 1 B, F m := by
  have eq : tau a * (∑ m ∈ Icc 1 B, F m) =
      ∑ r ∈ a.divisors ×ˢ Icc 1 B, F r.2 := by
    simp only [sum_product, sum_const, nsmul_eq_mul, tau]
  rw [eq]
  refine sum_injected (fun d => (a.gcd d,source a d)) ?_ ?_ (fun _ _ => le_rfl)
    (fun _ _ => hF _)
  · intro d hd
    obtain ⟨hd,hb⟩ := mem_Icc.mp hd
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,ha.ne'⟩,
      mem_Icc.mpr ⟨source_pos a hd,(source_le ..).trans hb⟩⟩
  · intro d _ e _ h
    have := congrArg (fun q : ℕ × ℕ => q.1 * q.2) h
    simpa only [source_mul] using this

namespace Packet

variable (P : Packet ξ T)

def rowPart (d g : ℕ) (c : ℕ → ℂ) (f : ℕ → Row d) : Row d :=
  ∑ a ∈ P.byGcd d g, c a • f a

theorem rowPart_sum (hd : 0 < d) (c : ℕ → ℂ) (f : ℕ → Row d) :
    ∑ g ∈ channels (ξ := ξ) (T := T) d, P.rowPart d g c f =
      ∑ a ∈ P.digits, c a • f a := P.sum_routes hd _

theorem byGcd_energy (h : Scale ξ T) (hd : 0 < d) (g : ℕ)
    {c : ℕ → ℂ} (hc : ∀ a ∈ P.digits, ‖c a‖ ≤ P.w a)
    (f : ℕ → Row d) (F : ℕ → ℝ) (hf : ∀ a ∈ P.digits, powerRow (f a) ≤ a.gcd d * F a)
    (hF : ∀ a ∈ P.digits, 0 ≤ F a) :
    powerRow (P.rowPart d g c f) ≤ growth T (4*gamma ξ) *
      ∑ a ∈ P.byGcd d g, P.w a * F a := by
  have sub : P.byGcd d g ⊆ P.digits := filter_subset ..
  have nw : ∀ a ∈ P.byGcd d g, 0 ≤ P.w a := fun a ha => P.nonneg (sub ha)
  refine (powerRow_weighted _ f P.w nw c (fun a ha => hc a (sub ha))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (P.gcd_weight h hd g)
    (sum_nonneg fun a ha => mul_nonneg (nw a ha) (hF a (sub ha))))
  rw [mul_assoc, mul_sum _ _ (g:ℝ)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a ha => ?_) (sum_nonneg nw)
  have he := hf a (sub ha)
  rw [(mem_filter.mp ha).2] at he
  rw [mul_left_comm (g:ℝ)]
  exact mul_le_mul_of_nonneg_left he (nw _ ha)

theorem row_energy (h : Scale ξ T) (hd : 0 < d) (hl : log d ≤ T^50)
    {c : ℕ → ℂ} (hc : ∀ a ∈ P.digits, ‖c a‖ ≤ P.w a)
    (f : ℕ → Row d) (F : ℕ → ℝ) (hf : ∀ a ∈ P.digits, powerRow (f a) ≤ a.gcd d * F a)
    (hF : ∀ a ∈ P.digits, 0 ≤ F a) :
    powerRow (∑ a ∈ P.digits, c a • f a) ≤ growth T (58*ξ) *
      ∑ a ∈ P.digits, P.w a * F a := by
  rw [← P.rowPart_sum hd c f]
  refine (powerRow_sum ..).trans ?_
  have h1 := h.primes d hd hl
  refine le_trans (mul_le_mul h1 (sum_le_sum fun g _ =>
    P.byGcd_energy h hd g hc f F hf hF) (sum_nonneg fun _ _ => powerRow_nonneg _) (growth_pos ..).le) ?_
  rw [← mul_sum, P.sum_routes hd, ← mul_assoc, growth_mul]
  exact mul_le_mul_of_nonneg_right ((growth_le h.time).mpr (by linarith [h.sizes.1,h.sizes.2]))
    (sum_nonneg fun a ha => mul_nonneg (P.nonneg ha) (hF _ ha))

def op (B : ℕ) (c : ℕ → ℕ → ℂ) : Space B →ₗ[ℂ] Space B :=
  ∑ a ∈ P.digits, transport B a (c a)

def fits (c : ℕ → ℕ → ℂ) := ∀ a ∈ P.digits, ∀ d, ‖c a d‖ ≤ P.w a

theorem op_row (c : ℕ → ℕ → ℂ) (f : Space B) (hd : 0 < d) (hb : d ≤ B) :
    row (P.op B c f) d =
      ∑ a ∈ P.digits, c a d • kick a d (row f (source a d)) := by
  rw [op, LinearMap.sum_apply]
  funext x
  rw [row_sum, Finset.sum_apply]
  exact sum_congr rfl fun a _ => by rw [transport_row _ _ _ hd hb]

theorem sum_shift (h : Scale ξ T) (B : ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ a m, 0 ≤ F a m) :
    ∑ d ∈ Icc 1 B, ∑ a ∈ P.digits, P.w a * F a (source a d) ≤
      growth T (gamma ξ) * ∑ m ∈ Icc 1 B, ∑ a ∈ P.digits, P.w a * F a m := by
  rw [sum_comm, sum_comm (s := Icc 1 B), mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [← mul_sum, ← mul_sum, mul_left_comm (growth ..)]
  refine mul_le_mul_of_nonneg_left ((sum_source (P.positive ha) B _ (hF a)).trans ?_)
    (P.nonneg ha)
  exact mul_le_mul_of_nonneg_right
    (h.tau _ (P.positive ha) (by linarith [P.top ha,h.time])) (sum_nonneg fun _ _ => hF ..)

theorem energy (h : Scale ξ T) (hb : log B ≤ T^50)
    {c : ℕ → ℕ → ℂ} (hc : P.fits c) (f : Space B) :
    ‖P.op B c f‖^2 ≤ growth T (59*ξ) * ‖f‖^2 := by
  rw [← power_total, ← power_total f]
  refine le_trans (sum_le_sum (g := fun d => growth T (58*ξ) * ∑ a ∈ P.digits,
    P.w a * powerRow (row f (source a d))) ?_) ?_
  · intro d hd
    obtain ⟨hp,hq⟩ := mem_Icc.mp hd
    rw [P.op_row c f hp hq]
    exact P.row_energy h hp (h.mono hb hp hq) (fun a ha => hc a ha d) _
      (fun a => powerRow (row f (source a d))) (fun a _ => kick_power a hp _)
      (fun _ _ => powerRow_nonneg _)
  · rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (P.sum_shift h B
      (fun _ l => powerRow (row f l)) (fun _ _ => powerRow_nonneg _)) (growth_pos ..).le).trans ?_
    simp only [← sum_mul]
    rw [← mul_assoc, growth_mul]
    refine mul_le_mul ((growth_le h.time).mpr (by linarith [h.sizes.1,h.sizes.2])) ?_
      (sum_nonneg fun _ _ => mul_nonneg (sum_nonneg fun _ ha => P.nonneg ha)
        (powerRow_nonneg _)) (growth_pos ..).le
    exact sum_le_sum fun _ _ => mul_le_of_le_one_left (powerRow_nonneg _) P.mass


theorem basic (h : Scale ξ T) (hb : log B ≤ T^50)
    {c : ℕ → ℕ → ℂ} (hc : P.fits c) (f : Space B) :
    ‖P.op B c f‖ ≤ growth T (30*ξ) * ‖f‖ := by
  refine le_of_sq_le_sq ((P.energy h hb hc f).trans ?_)
    (mul_nonneg (growth_pos ..).le (norm_nonneg _))
  rw [mul_pow, growth_pow]
  exact mul_le_mul_of_nonneg_right ((growth_le h.time).mpr (by push_cast; linarith [h.pos]))
    (sq_nonneg _)

def parts (c : ℕ → ℕ → ℂ) (f : Space B) (d g : ℕ) : Row d :=
  P.rowPart d g (fun a => c a d) fun a => kick a d (row f (source a d))

theorem parts_sum (c : ℕ → ℕ → ℂ) (f : Space B) (hd : 0 < d) (hb : d ≤ B) :
    ∑ g ∈ channels (ξ := ξ) (T := T) d, P.parts c f d g = row (P.op B c f) d := by
  rw [P.op_row _ _ hd hb]
  exact P.rowPart_sum hd _ _

theorem parts_energy (h : Scale ξ T) {c : ℕ → ℕ → ℂ} (hc : P.fits c) (f : Space B) :
    ∑ d ∈ Icc 1 B, ∑ g ∈ channels (ξ := ξ) (T := T) d, powerRow (P.parts c f d g) ≤
      growth T (5*gamma ξ) * ‖f‖^2 := by
  rw [← power_total f]
  refine le_trans (sum_le_sum (g := fun d => growth T (4*gamma ξ) * ∑ a ∈ P.digits,
    P.w a * powerRow (row f (source a d))) ?_) ?_
  · intro d hd
    have hp : 0 < d := (mem_Icc.mp hd).1
    rw [← P.sum_routes hp, mul_sum]
    refine sum_le_sum fun g _ => ?_
    exact P.byGcd_energy h hp g (fun a ha => hc a ha d) _
      (fun a => powerRow (row f (source a d))) (fun a _ => kick_power a hp _)
      (fun _ _ => powerRow_nonneg _)
  · rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (P.sum_shift h B
      (fun _ l => powerRow (row f l)) (fun _ _ => powerRow_nonneg _)) (growth_pos ..).le).trans ?_
    simp only [← sum_mul]
    rw [← mul_assoc, growth_mul, show 4*gamma ξ + gamma ξ = 5*gamma ξ by ring]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ =>
      mul_le_of_le_one_left (powerRow_nonneg _) P.mass) (growth_pos ..).le

end Packet

end

end Paper
end PierceResidues
