module

public import PierceObservable

/-!
# The record and its distance stated with atom probabilities
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}

variable {α β κ : Type*} {s : Finset ℕ} {E : ℝ}

/-- Sum over the union of the two finite supports. -/
def atomDistance (s : Finset α) (p : α → ℝ) (f : α → κ)
    (t : Finset β) (q : β → ℝ) (g : β → κ) :=
  ∑ r ∈ s.image f ∪ t.image g,
    |(∑ i ∈ s with f i = r, p i) - (∑ j ∈ t with g j = r, q j)|

theorem atomDistance_iff (s : Finset α) (p : α → ℝ) (f : α → κ)
    (t : Finset β) (q : β → ℝ) (g : β → κ) :
    atomDistance s p f t q g ≤ E ↔
    distanceLE (fun l => ∑ i ∈ s, p i * l (f i)) (fun l => ∑ j ∈ t, q j * l (g j)) E := by
  let U := s.image f ∪ t.image g
  have hf (i : α) (hi : i ∈ s) : f i ∈ U := mem_union_left _ (mem_image_of_mem _ hi)
  have hg (j : β) (hj : j ∈ t) : g j ∈ U := mem_union_right _ (mem_image_of_mem _ hj)
  rw [funext (fibres hf p),funext (fibres hg q),distanceLE_iff]
  rfl

def digitRecord (N D : ℕ) (u : Finset ℕ) : Record :=
  (fun i => (u.filter fun a => D^i ≤ a ∧ a < D^(i+1)).card, Nat.gcd N (∏ a ∈ u, a))

def observed (N D X m : ℕ) := digitRecord N D ((fullWord N m).toFinset.filter (· < X))

theorem digitRecord_eq (hd : 2 ≤ D) (hu : u ∈ words 1 X) :
    digitRecord N D u = record N D u :=
  Prod.ext (funext (fun i => (hist_explicit hd hu i).symm)) rfl

theorem observed_eq (hd : 2 ≤ D) (hx : 1 ≤ X) {m : ℕ} (hm : m ≤ N) :
    observed N D X m = record N D (digits N X m) := by
  rw [observed,← below_cutoff hx hm,digitRecord_eq hd (mem_words.mpr (digits_subset hx hm))]

def gridDistance (N D X : ℕ) (s : Finset ℕ) :=
  atomDistance s (fun _ => 1/(s.card:ℝ)) (observed N D X)
    (Ico 1 X).powerset (independentWord 1 X) (digitRecord N D)

def jointDistance (N D X : ℕ) :=
  atomDistance (Icc 1 N) (fun _ => 1/(N:ℝ))
    (fun m => (Nat.gcd m N, observed N D X m))
    (Icc 1 N ×ˢ (Ico 1 X).powerset)
    (fun z => 1/(N:ℝ) * independentWord 1 X z.2)
    (fun z => (Nat.gcd z.1 N, digitRecord N D z.2))

theorem observed_grid (hd : 2 ≤ D) (hx : 1 ≤ X) (hs : Grid N s) (l : Record → ℝ) :
    ∑ m ∈ s, 1/(s.card:ℝ) * l (observed N D X m) = gridLaw N D X s l := by
  rw [gridLaw,avg,← mul_sum,one_div,div_eq_inv_mul]
  exact congrArg (_ * ·) (sum_congr rfl fun m h => by rw [observed_eq hd hx (mem_Icc.mp (hs.sub h)).2])

theorem independent_model (hd : 2 ≤ D) (hx : 1 ≤ X) (l : Record → ℝ) :
    ∑ u ∈ (Ico 1 X).powerset, independentWord 1 X u * l (digitRecord N D u) =
      modelLaw N D X l := by
  refine sum_congr rfl fun u hu => ?_
  rw [independent_mass le_rfl hx hu,digitRecord_eq hd (X := X) hu]

theorem gridDistance_iff (hd : 2 ≤ D) (hx : 1 ≤ X) (hs : Grid N s) :
    gridDistance N D X s ≤ E ↔ distanceLE (gridLaw N D X s) (modelLaw N D X) E := by
  rw [gridDistance,atomDistance_iff,funext (observed_grid hd hx hs),
    funext (independent_model (N := N) hd hx)]

theorem jointDistance_iff (hd : 2 ≤ D) (hx : 1 ≤ X) :
    jointDistance N D X ≤ E ↔ distanceLE (jointGrid N D X) (jointModel N D X) E := by
  rw [jointDistance,atomDistance_iff]
  apply iff_of_eq
  congr 1
  · funext l
    rw [jointGrid,avg,full_card,← mul_sum,one_div,div_eq_inv_mul]
    exact congrArg (_ * ·) (sum_congr rfl fun m hm => by rw [observed_eq hd hx (mem_Icc.mp hm).2])
  funext l
  rw [jointModel,avg,full_card,one_div,div_eq_inv_mul,mul_sum,sum_product]
  refine sum_congr rfl fun m _ => ?_
  change _ = (N:ℝ)⁻¹ * modelLaw N D X (fun r => l (Nat.gcd m N,r))
  rw [← independent_model (N := N) hd hx (fun r => l (Nat.gcd m N,r)),mul_sum]
  exact sum_congr rfl fun _ _ => by simp [mul_assoc]

end

end Paper
end PierceResidues
