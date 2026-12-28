-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.ChordDefs
public import Segments.ZonotopeProduct
public import Segments.PrismWhiten

@[expose] public section
noncomputable section
namespace Segments

set_option autoImplicit false
open Set MeasureTheory Filter Topology

namespace Chord

/-- The strict branch with identity covariance and a vertical segment. -/
def VerticalStrictAt (h : ℕ) : Prop :=
  ∀ (V : Set (Vec (h + 1))) (b : ℝ),
    IsCompact V → Convex ℝ V → (∀ x, x ∈ V ↔ -x ∈ V) → 0 < b →
    Body (addSegment V (vertical h) b) →
    cov (addSegment V (vertical h) b) = 1 →
    HasDerivAt (fun t => iso (addSegment V (vertical h) t)) 0 b →
    volume.real V ≤ 6 / ((h : ℝ) + 7) * volume.real (addSegment V (vertical h) b) →
    ¬ Prism (addSegment V (vertical h) b) (vertical h) →
    iso (addSegment V (vertical h) b) < iso (base V)

def VerticalStrict : Prop := ∀ {h : ℕ}, 2 ≤ h → VerticalStrictAt h

section Segment
variable {n : ℕ} {V K : Set (Vec n)} {e d : Vec n} {b c : ℝ}
  {A : Vec n ≃ₗ[ℝ] Vec n}

private theorem segmentBody (hk : IsCompact V) (hv : Convex ℝ V)
    (hs : ∀ x, x ∈ V ↔ -x ∈ V) (hi : (interior (addSegment V e b)).Nonempty) :
    Body (addSegment V e b) := by
  refine ⟨Zono.compact_segment hk e b, ?_, ?_, hi⟩
  · rintro _ ⟨v, hv', t, ht, rfl⟩ _ ⟨w, hw, s, hs', rfl⟩ a d ha hd had
    refine ⟨a • v + d • w, hv hv' hw ha hd had, a • t + d • s,
      convex_Icc (-b) b ht hs' ha hd had, ?_⟩
    rw [smul_add, smul_add, add_smul, smul_smul, smul_smul,
      smul_eq_mul, smul_eq_mul, add_add_add_comm]
  · have neg_mem : ∀ x ∈ addSegment V e b, -x ∈ addSegment V e b := by
      rintro _ ⟨v, hv', t, ⟨ht, ht'⟩, rfl⟩
      refine ⟨-v, (hs v).mp hv', -t, ⟨neg_le_neg ht', neg_le.mp ht⟩, ?_⟩
      rw [neg_smul, neg_add]
    exact fun x => ⟨neg_mem x, fun hx => neg_neg x ▸ neg_mem (-x) hx⟩

/-- An invertible linear change of coordinates rescales every segment parameter. -/
private theorem segmentImage (hc : 0 < c) (ha : A e = c • d)
    (S : Set (Vec n)) (t : ℝ) :
    A '' addSegment S e t = addSegment (A '' S) d (t*c) := by
  ext x
  constructor
  · rintro ⟨_, ⟨v, hv, s, ⟨hs, hs'⟩, rfl⟩, rfl⟩
    refine ⟨A v, ⟨v, hv, rfl⟩, s*c, ⟨?_, mul_le_mul_of_nonneg_right hs' hc.le⟩, ?_⟩
    · rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right hs hc.le
    · rw [map_add, map_smul, ha, smul_smul]
  · rintro ⟨_, ⟨v, hv, rfl⟩, s, ⟨hs, hs'⟩, rfl⟩
    refine ⟨v + (s/c) • e, ⟨v, hv, s/c,
      ⟨(le_div_iff₀ hc).mpr ?_, (div_le_iff₀ hc).mpr hs'⟩, rfl⟩, ?_⟩
    · rwa [neg_mul]
    · rw [map_add, map_smul, ha, smul_smul, div_mul_cancel₀ _ hc.ne']

private theorem prismPullback (hc : 0 < c) (ha : A e = c • d)
    (hp : Prism (A '' K) d) : Prism K e := by
  obtain ⟨S, l, t, hk, hv, hl, hz, ht, heq⟩ := hp
  refine ⟨A.symm '' S, c⁻¹ • (l.comp A.toLinearMap), t/c,
    hk.image A.symm.toContinuousLinearEquiv.continuous,
    hv.linear_image A.symm.toLinearMap, ?_, ?_, div_pos ht hc, ?_⟩
  · change c⁻¹ * l (A e) = 1
    rw [ha, map_smul, hl, smul_eq_mul, mul_one, inv_mul_cancel₀ hc.ne']
  · rintro _ ⟨x, hx, rfl⟩
    change c⁻¹ * l (A (A.symm x)) = 0
    rw [A.apply_symm_apply, hz x hx, mul_zero]
  · apply A.injective.image_injective
    rw [heq, segmentImage hc ha, div_mul_cancel₀ _ hc.ne', Set.image_image]
    simp

/-- The inverse reparametrization gives the same functional in a neighborhood
of the new length, so its derivative still vanishes. -/
private theorem stationaryImage (hk : IsCompact V) (hc : 0 < c) (ha : A e = c • d)
    (hd : HasDerivAt (fun t => iso (addSegment V e t)) 0 b) :
    HasDerivAt (fun t => iso (addSegment (A '' V) d t)) 0 (b*c) := by
  have hscale := (hasDerivAt_id' (b*c)).div_const c
  have hcomp := hd.comp_of_eq (b*c) hscale (mul_div_cancel_right₀ b hc.ne').symm
  rw [zero_mul] at hcomp
  apply hcomp.congr_of_eventuallyEq
  filter_upwards with t
  change iso (addSegment (A '' V) d t) = iso (addSegment V e (t/c))
  rw [← Zono.iso_linear A (Zono.compact_segment hk e (t/c)), segmentImage hc ha,
    div_mul_cancel₀ _ hc.ne']

end Segment

variable {h : ℕ} {V : Set (Vec (h+1))} {e : Vec (h+1)}
  {A : Vec (h+1) ≃ₗ[ℝ] Vec (h+1)} {b c : ℝ}
  {B : Matrix (Fin h) (Fin (h+1)) ℝ}

/-- The linear equivalence of the two quotient coordinate systems. After
pullback by `A.symm`, the projection kills the first coordinate. Hence we
can choose the representative with first coordinate zero. -/
theorem verticalQuotientEquiv (p : Projection e B) (hc : 0 < c)
    (ha : A e = c • vertical h) :
    ∃ L : Vec h ≃ₗ[ℝ] Vec h, ∀ x, L (A x ∘ Fin.succ) = B.mulVec x := by
  let F := B.mulVecLin.comp A.symm.toLinearMap
  have hF (x : Vec (h+1)) : F (A x) = B.mulVec x := by simp [F]
  have hz : F (vertical h) = 0 := by
    have he := (hF e).trans p.1
    rw [ha, map_smul] at he
    exact (smul_eq_zero_iff_right hc.ne').mp he
  let J : Vec h →ₗ[ℝ] Vec (h+1) := LinearMap.vecCons 0 LinearMap.id
  have split (x : Vec (h+1)) : J (x ∘ Fin.succ) + x 0 • vertical h = x := by
    funext i
    cases i using Fin.cases <;> simp [J, vertical]
  let L := F.comp J
  have hL (x : Vec (h+1)) : L (A x ∘ Fin.succ) = B.mulVec x := by
    have hx := congrArg F (split (A x))
    rw [map_add, map_smul, hz, smul_zero, add_zero, hF] at hx
    exact hx
  have hon : Function.Surjective L := by
    intro y
    exact ⟨_, (hL (B.transpose.mulVec y)).trans (Zono.right_inv p y)⟩
  exact ⟨LinearEquiv.ofBijective L ⟨LinearMap.injective_iff_surjective.mpr hon, hon⟩, hL⟩

/-- The original projection of the whole body and the normalized base of
the summand have equal isotropic constants, even for a flat summand. -/
theorem iso_base_linear_image (p : Projection e B) (hc : 0 < c)
    (ha : A e = c • vertical h) (hk : IsCompact V) (hb : 0 ≤ b) :
    iso (base (A '' V)) = iso (B.mulVec '' addSegment V e b) := by
  obtain ⟨L, hL⟩ := verticalQuotientEquiv p hc ha
  have him : L '' base (A '' V) = B.mulVec '' addSegment V e b := by
    rw [base, Set.image_image, Set.image_image]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ⟨x, hx, 0, ⟨neg_nonpos.mpr hb, hb⟩, by simp⟩, (hL x).symm⟩
    · rintro ⟨_, ⟨x, hx, t, _, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      change L (A x ∘ Fin.succ) = B.mulVecLin (x + t • e)
      rw [hL, map_add, map_smul, show B.mulVecLin e = 0 from p.1, smul_zero, add_zero]
      rfl
  have hbase : IsCompact (base (A '' V)) :=
    (hk.image A.toContinuousLinearEquiv.continuous).image (by fun_prop)
  rw [← him, Zono.iso_linear L hbase]

/-- Section 2 reduction to identity covariance, vertical direction, and the
non-prism branch. No interior assumption on the summand is needed. -/
theorem strict_of_vertical_at {h : ℕ} (strict : VerticalStrictAt h) :
  ∀ (V : Set (Vec (h + 1))) (e : Vec (h + 1)) (b : ℝ),
    IsCompact V → Convex ℝ V → (∀ x, x ∈ V ↔ -x ∈ V) → normSq e = 1 → 0 < b →
    (interior (addSegment V e b)).Nonempty →
    HasDerivAt (fun t => iso (addSegment V e t)) 0 b →
    volume.real V ≤ 6 / ((h : ℝ) + 7) * volume.real (addSegment V e b) →
    ∀ B : Matrix (Fin h) (Fin (h+1)) ℝ, Projection e B →
      let K := addSegment V e b
      let Q := B.mulVec '' K
      ¬ Prism K e → iso K < iso Q := by
  intro V e b hk hv hs he hb hi hd hm B p
  dsimp only
  intro hnp
  have hK := segmentBody hk hv hs hi
  obtain ⟨A, c, hc, ha, hw⟩ := whiten_vertical hK he
  change A e = c • vertical h at ha
  have him := segmentImage hc ha V b
  rw [← Zono.iso_linear A hK.compact, ← iso_base_linear_image p hc ha hk hb.le, him]
  refine strict (A '' V) (b*c) (hk.image A.toContinuousLinearEquiv.continuous)
    (hv.linear_image A.toLinearMap) ?_ (mul_pos hb hc) ?_ ?_
    (stationaryImage hk hc ha hd) ?_ ?_
  · intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, (hs x).mp hx, map_neg A x⟩
    · rintro ⟨x, hx, hxy⟩
      refine ⟨-x, (hs x).mp hx, ?_⟩
      rw [map_neg, hxy, neg_neg]
  · rw [← him]
    exact hK.linear_image A
  · rw [← him]
    exact hw
  · rw [← him, Zono.volume_linear A hk, Zono.volume_linear A hK.compact,
      mul_left_comm (6 / ((h : ℝ) + 7))]
    exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
  · rw [← him]
    exact fun hp => hnp (prismPullback hc ha hp)

theorem stationaryComparison_of_verticalStrict (strict : VerticalStrict) :
    StationaryComparison := by
  apply stationaryComparison_of_strict
  intro h hh
  exact strict_of_vertical_at (strict hh)

end Chord

end Segments
