module

public import PierceRows

/-!
# Projecting the input in an actual last-digit pairing
-/

@[expose] public section

namespace PierceResidues
namespace Paper

open Finset ZMod AddChar
open scoped Classical ComplexConjugate

noncomputable section

variable {a b d m n j u v g h k D : ℕ} {T ξ β : ℝ}

def plain (h : m ∣ n) (c : (ZMod m)ˣ) (f : Row m) : Row n :=
  fun x => f (c * unitsMap h x)

theorem kick_pair [NeZero d] [NeZero n] (hn : n ∣ d)
    (ha : source a d ∣ n) (hb : source b d ∣ n)
    (f : Row (source a d)) (q : Row (source b d)) :
    pairing (kick a d f) (kick b d q) / (d.totient:ℂ) =
      pairing (plain ha (turn a (NeZero.pos d)) f) (plain hb (turn b (NeZero.pos d)) q)
        / (n.totient:ℂ) := by
  let F (x : (ZMod n)ˣ) := conj (plain ha (turn a (NeZero.pos d)) f x) *
    plain hb (turn b (NeZero.pos d)) q x
  simp only [pairing, unitsAt_all]
  refine Eq.trans ?_ (Fourier.uniform_units hn F)
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have he : conj (phase d (-(x:ZMod d))) * phase d (-(x:ZMod d)) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, phase_norm]
    norm_num
  simp only [kick_eval _ (NeZero.pos d), F, plain, Fourier.reduce_twice hn, map_mul]
  rw [mul_mul_mul_comm, he, one_mul]
  rfl

/-- A row created with preceding gcd k has a single additive phase on
each fiber down to m/k. -/
def phased (k : ℕ) (f : Row m) : Prop :=
  ∃ h : m/k ∣ m, ∃ F : Row (m/k), ∀ x, f x = phase m (-(x:ZMod m)) * F (unitsMap h x)

theorem phased_smul {f : Row m} (h : phased k f) (z : ℂ) : phased k (z • f) := by
  obtain ⟨h,F,hf⟩ := h
  exact ⟨h,z • F,fun x => by simp only [Pi.smul_apply, smul_eq_mul, hf, mul_left_comm]⟩

theorem phased_kick (a : ℕ) (hm : 0 < m) (f : Row (source a m)) :
    phased (a.gcd m) (kick a m f) :=
  ⟨source_dvd a m, fun y => f (turn a hm * (show (ZMod (source a m))ˣ from y)), fun x => kick_eval a hm f x⟩

theorem phased_sum {ι : Type*} {s : Finset ι} (hk : k ∣ m) {f : ι → Row m}
    (hp : ∀ i ∈ s, phased k (f i)) : phased k (∑ i ∈ s, f i) := by
  let h := Nat.div_dvd_of_dvd hk
  have hx : ∀ i ∈ s, ∃ F : Row (m/k), ∀ x, f i x = phase m (-(x:ZMod m)) * F (unitsMap h x) :=
    fun i hi => (hp i hi).choose_spec
  choose! F hF using hx
  refine ⟨h, ∑ i ∈ s, F i, fun x => ?_⟩
  simp only [Finset.sum_apply, mul_sum]
  exact sum_congr rfl fun i hi => hF _ hi x

theorem descend (h : m ∣ n) (hD : D ∣ n) (he : m ∣ n/D)
    (c : (ZMod m)ˣ) (f : Row m) :
    ∃ F : Row (n/D), ∀ x, plain h c f x = F (unitsMap (Nat.div_dvd_of_dvd hD) x) := by
  exact ⟨plain he c f, fun x => by rw [plain, plain, Fourier.reduce_twice]⟩

theorem last_phase [NeZero n] [NeZero d] (r : ReducedPair a b d j g h n u v)
    (ha : source a d ∣ n) (x : (ZMod n)ˣ) :
    phase (source a d) (-((turn a (NeZero.pos d) * unitsMap ha x : (ZMod (source a d))ˣ) :
      ZMod (source a d))) = stdAddChar ((u:ZMod n) * x.val) := by
  have := NeZero.mk (source_pos a (NeZero.pos d)).ne'
  rw [Units.val_mul, turn, Units.val_neg, coe_unitOfCoprime, unit_reduction, neg_mul, neg_neg]
  have e := phase_scale r.left.1 ((↑(a / a.gcd d):ℤ) * x.val.val)
  simp only [Int.cast_mul, Int.cast_natCast] at e
  rw [← e, ← mul_assoc, ← Nat.cast_mul, r.left.2, natCast_zmod_val, phase_eq]

theorem phase_descend [NeZero n] [NeZero d] (r : ReducedPair a b d j g h n u v)
    (ha : source a d ∣ n) (hk : k ∣ source a d) (hd : D ∣ k) (hD : D ∣ n)
    {f : Row (source a d)} (hf : phased k f) :
    ∃ F : Row (n/D), plain ha (turn a (NeZero.pos d)) f =
      Fourier.mode (Nat.div_dvd_of_dvd hD) (-(u:ZMod n)).val F := by
  obtain ⟨hk',F,hF⟩ := hf
  have h0 : source a d / k ∣ n/D :=
    (Nat.dvd_div_iff_mul_dvd hD).mpr ((mul_dvd_mul_right hd _).trans
      (by rw [Nat.mul_div_cancel' hk]; exact ha))
  refine ⟨fun x => F (unitsMap hk' (turn a (NeZero.pos d)) * unitsMap h0 x), ?_⟩
  funext x
  rw [plain, hF, last_phase r ha, map_mul (unitsMap hk'), Fourier.reduce_twice,
    Fourier.mode, natCast_zmod_val, neg_mul, neg_neg, Fourier.reduce_twice]


theorem replace_last [NeZero d] [NeZero n]
    (r : ReducedPair a b d j g h n u v) (hD : D ∣ n) (hs : Squarefree D) (hh : D.Coprime h)
    (hp : D ∣ source b d) (f : Row (source a d)) (q : Row (source b d))
    {p t : ℕ} (ht : (t:ZMod D) * (-(v:ZMod D)) = (p:ZMod D))
    (hm : ∃ F : Row (n/D), plain (dvd_of_mul_left_dvd (dvd_of_eq r.left.1))
      (turn a (NeZero.pos d)) f = Fourier.mode (Nat.div_dvd_of_dvd hD) p F) :
    pairing (kick a d f) (kick b d q) =
      pairing (kick a d f) (kick b d (sliceRow D t q)) := by
  have := NeZero.mk hs.ne_zero
  have := NeZero.mk (source_pos b (NeZero.pos d)).ne'
  have := NeZero.mk (left_ne_zero_of_mul (r.flip.left.1.trans_ne (NeZero.ne n)))
  have hd : n ∣ d := dvd_of_mul_left_dvd (dvd_of_eq r.jd)
  have ha : source a d ∣ n := dvd_of_mul_left_dvd (dvd_of_eq r.left.1)
  have hb : source b d ∣ n := dvd_of_mul_left_dvd (dvd_of_eq r.flip.left.1)
  have ht' : (t:ZMod D) * ((turn b (NeZero.pos d)).val.cast : ZMod D) * (h:ZMod D) =
      (p:ZMod D) - (↑(0:ℕ):ZMod D) := by
    rw [turn, Units.val_neg, coe_unitOfCoprime, ← castHom_apply (h := hp), map_neg,
      map_natCast, Nat.cast_zero, sub_zero, mul_assoc, neg_mul, mul_comm _ (h:ZMod D),
      ← Nat.cast_mul, r.flip.left.2, ht]
  have hd' : (d.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  obtain ⟨F,hF⟩ := hm
  rw [← div_left_inj' hd', kick_pair hd ha hb, kick_pair hd ha hb, hF, pairing, pairing,
    unitsAt_all, sliceRow_eq hp]
  have e (q : Row (source b d)) :
      plain hb (turn b (NeZero.pos d)) q =
        Fourier.twisted hb (turn b (NeZero.pos d)) 0 q := by
    funext
    simp [plain, Fourier.twisted]
  rw [e, e]
  exact congrArg (fun z : ℂ => z / n.totient)
    (Fourier.replace_input hb r.flip.left.1.symm hD hs hh _ _ _ _ ht' F q)

theorem wide_pairing (hd : 0 < d) (r : ReducedPair a b d j g h n u v)
    (hg : D ∣ g) (hc : D.Coprime h) (pr : Projector ξ T β (source b d) D)
    (f : Row (source a d)) (q : Row (source b d)) :
    pairing (kick a d f) (kick b d q) =
      pairing (kick a d f) (kick b d (sliceRow D 0 q)) := by
  have hn : 0 < n := Nat.pos_of_mul_pos_left (r.jd.symm ▸ hd : 0 < j*n)
  have := NeZero.mk hd.ne'
  have := NeZero.mk hn.ne'
  have hD : D ∣ n := by rw [← r.left.1]; exact dvd_mul_of_dvd_left hg _
  refine replace_last r hD pr.sf hc pr.dvd f q (p := 0) (by simp) ?_
  have ha : source a d ∣ n := dvd_of_mul_left_dvd (dvd_of_eq r.left.1)
  have hm : source a d ∣ n/D := (Nat.dvd_div_iff_mul_dvd hD).mpr
    ((mul_dvd_mul_right hg _).trans (dvd_of_eq r.left.1))
  obtain ⟨F,hF⟩ := descend ha hD hm (turn a (NeZero.pos d)) f
  exact ⟨F,funext (fun x => by simpa [Fourier.mode] using hF x)⟩

theorem close_pairing (hd : 0 < d) (r : ReducedPair a b d j g h n u v)
    (hk : k ∣ source a d) (hD : D ∣ k) (hc : D.Coprime h) (cv : D.Coprime v)
    (pr : Projector ξ T β (source b d) D)
    {f : Row (source a d)} (hf : phased k f) (q : Row (source b d)) :
    pairing (kick a d f) (kick b d q) =
      pairing (kick a d f) (kick b d (sliceRow D (ratioPhase D u v).val q)) := by
  have hn : 0 < n := Nat.pos_of_mul_pos_left (r.jd.symm ▸ hd : 0 < j*n)
  have := NeZero.mk hd.ne'
  have := NeZero.mk hn.ne'
  have := NeZero.mk pr.sf.ne_zero
  have ha : source a d ∣ n := dvd_of_mul_left_dvd (dvd_of_eq r.left.1)
  have hm := (hD.trans hk).trans ha
  refine replace_last r hm pr.sf hc pr.dvd f q ?_ (phase_descend r ha hk hD hm hf)
  rw [natCast_zmod_val, mul_neg, ratio_mul cv]
  simpa only [map_natCast, map_neg] using
    (congrArg (castHom hm (ZMod D)) (natCast_zmod_val (-(u:ZMod n)))).symm

end

end Paper
end PierceResidues
