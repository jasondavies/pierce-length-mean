module

public import PierceEarliest

/-!
# Prescribing the two counts up to the first exception
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset Real Filter
open scoped Classical

noncomputable section

variable {n N a d A Y C R B j X D Q : ℕ} {ξ T σ M b : ℝ}
  {u v : Finset ℕ} {r t : Div n} {ι : Type*}


def ways (k j : ℕ) :=
  ((range (j+1)) ×ˢ (range (j+1))).filter (fun p => p.1+p.2 ≤ j ∧ 0 < p.2 ∧ p.2 ≤ k)

theorem ways_iff {k j i l : ℕ} :
    (i,l) ∈ ways k j ↔ i+l ≤ j ∧ 0 < l ∧ l ≤ k := by
  simp only [ways,mem_filter,mem_product,mem_range]
  omega

theorem ways_card (k j : ℕ) : (ways k j).card ≤ (j+1)^2 := by
  refine (card_filter_le ..).trans ?_
  rw [card_product,card_range,sq]

namespace Tiling

variable (P : Tiling D ξ T A C) {J : Slot ξ T} {k i l : ℕ} {w : Finset ℕ}

def breakdown (hj : J ∈ P.bins) (k j : ℕ) (p : ℕ × ℕ) : Gate :=
  combineTests J.Y (atCount (P.front hj).clean p.1)
    (combineTests J.R (atCount (fun m v => ¬ordinary ξ T m v) p.2)
      (atCount ((P.back hj).exactScore (k-p.2)) (j-(p.1+p.2))))

theorem mark_iff (hj : J ∈ P.bins) (hn : 0 < n) (hu : u ∈ words A J.Y)
    (hv : v ∈ words J.Y J.R) (hw : w ∈ words J.R C) :
    P.mark k j J n (u ∪ (v ∪ w)) ↔
    (P.front hj).clean n u ∧ ¬ordinary ξ T (after n u) v ∧
    u.card + (v.card + w.card) = j ∧
    v.card + (P.back hj).score (after (after n u) v) w = k := by
  have ht := adjacent_union J.order.le (P.inside _ hj).2 hv hw
  rw [mark,atCount,exactScore,P.firstBad_iff hj hn hu hv hw,
    card_union_of_disjoint (adjacent_disjoint hu ht),card_union_of_disjoint (adjacent_disjoint hv hw)]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3,h4⟩
    rw [P.score_split hj hn hu hv hw h3 h4] at h2
    exact ⟨h3,h4,h1,h2⟩
  rintro ⟨h3,h4,h1,h2⟩
  rw [P.score_split hj hn hu hv hw h3 h4]
  exact ⟨⟨h1,h2⟩,h3,h4⟩

theorem breakdown_iff (hj : J ∈ P.bins) (hu : u ∈ words A J.Y)
    (hv : v ∈ words J.Y J.R) (hw : w ∈ words J.R C) (p : ℕ × ℕ) :
    P.breakdown hj k j p n (u ∪ (v ∪ w)) ↔
    (u.card = p.1 ∧ (P.front hj).clean n u) ∧
    (v.card = p.2 ∧ ¬ordinary ξ T (after n u) v) ∧
    w.card = j-(p.1+p.2) ∧ (P.back hj).score (after (after n u) v) w = k-p.2 := by
  have ht := adjacent_union J.order.le (P.inside _ hj).2 hv hw
  rw [breakdown,separate_tests hu ht,separate_tests hv hw]
  rfl

theorem breakdown_unique (hj : J ∈ P.bins) (n k j : ℕ) :
    UniquePart (ways k j) (P.breakdown hj k j) (P.mark k j J) n A C := by
  intro m hm _ z hz
  obtain ⟨u,hu,s,hs,rfl⟩ := word_parts (P.front hj).order
    (J.order.le.trans (P.inside _ hj).2) hz
  obtain ⟨v,hv,w,hw,rfl⟩ := word_parts J.order.le (P.inside _ hj).2 hs
  simp only [P.breakdown_iff hj hu hv hw,P.mark_iff hj hm hu hv hw]
  constructor
  · rintro ⟨i,l⟩ hp ⟨⟨h1,h2⟩,⟨h3,h4⟩,h5,h6⟩
    obtain ⟨h7,_,h8⟩ := ways_iff.mp hp
    simp only at h1 h3 h5 h6
    exact ⟨h2,h4,by omega,by omega⟩
  rintro ⟨h1,h2,h3,h4⟩
  have hp : 0 < v.card := card_pos.mpr (nonempty_iff_ne_empty.mpr fun e =>
    h2 (e.symm ▸ ordinary_empty ..))
  refine ⟨(u.card,v.card),⟨ways_iff.mpr ⟨by omega,hp,by omega⟩,⟨rfl,h1⟩,
    ⟨rfl,h2⟩,?_,?_⟩,?_⟩
  · simp only; omega
  · simp only; omega
  · rintro ⟨i,l⟩ ⟨_,⟨h,_⟩,⟨g,_⟩,_⟩
    exact Prod.ext h.symm g.symm

theorem three_batches (hj : J ∈ P.bins) (f : Bundle n B)
    (q : ℕ → ℂ) (ω : Weight N) (k j i l : ℕ) :
    batch n B q ω A C (P.breakdown hj k j (i,l)) f =
    batch n B q ω J.R C (atCount ((P.back hj).exactScore (k-l)) (j-(i+l)))
      (batch n B q ω J.Y J.R (atCount (fun m v => ¬ordinary ξ T m v) l)
        (batch n B q ω A J.Y (atCount (P.front hj).clean i) f)) := by
  rw [batch_joint _ _ _ J.pos J.order.le (P.back hj).order,batch_joint _ _ _ P.pos
    (P.front hj).order (J.order.le.trans (P.back hj).order)]
  rfl

end Tiling


end

end Paper
end PierceResidues
