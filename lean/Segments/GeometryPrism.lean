-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Geometry

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
namespace Segments
namespace Chord

set_option autoImplicit false

variable {h : ℕ}

variable {Q : Set (Vec h)} {m r : Vec h → ℝ} {b p : ℝ}

namespace Geometry

theorem radius_concave (hd : Data Q m r b) : ConcaveOn ℝ Q r := by
  refine ((hd.plus.add hd.minus).smul (c := (1/2 : ℝ)) (by norm_num)).congr ?_
  intro x _
  simp only [Pi.add_apply, smul_eq_mul]
  ring

/-- Zero variance gives equality on the open base. Boundedness is needed
before using the zero integral of the nonnegative square. -/
theorem radius_interior (hd : Data Q m r b)
    (hz : avg Q (fun x => (r x / avg Q r - 1)^2) = 0) :
    ∀ x ∈ interior Q, r x = avg Q r := by
  let f (t : ℝ) := (t / avg Q r - 1)^2
  have hcont : Continuous f := by unfold f; fun_prop
  have hfin := hd.body.compact.measure_lt_top (μ := volume)
  have hvol : 0 < volume Q :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume hd.body.full) (measure_mono interior_subset)
  have hpos : 0 < volume.real Q := ENNReal.toReal_pos hvol.ne' hfin.ne
  have hint : IntegrableOn (fun x => f (r x)) Q volume := by
    obtain ⟨C, hC⟩ := hd.bounded
    obtain ⟨M, hM⟩ :=
      (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn hcont.continuousOn
    refine Measure.integrableOn_of_bounded hfin.ne
      (hcont.measurable.comp hd.measurable_r).aestronglyMeasurable (M := M) ?_
    filter_upwards [ae_restrict_mem hd.body.compact.measurableSet] with x hx
    exact hM _ (abs_le.mp (hC x hx).2)
  have hzero : (∫ x in Q, f (r x)) = 0 := (div_eq_zero_iff.mp hz).resolve_right hpos.ne'
  have hae : (fun x => f (r x)) =ᵐ[volume.restrict Q] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).mp hzero
  have heq := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset interior_subset hae) isOpen_interior
    (hcont.comp_continuousOn (radius_concave hd).continuousOn_interior) continuousOn_const
  intro x hx
  have he : (r x / avg Q r - 1)^2 = 0 := heq hx
  have hone := sub_eq_zero.mp (sq_eq_zero_iff.mp he)
  have hn : avg Q r ≠ 0 := by
    intro hzero'
    simp [hzero'] at hone
  exact (div_eq_one_iff_eq hn).mp hone

/-- Points whose full vertical segment of half-length p is inside the band.
It suffices to test the center and the two endpoints. -/
def centers (K : Set (Vec (h+1))) (p : ℝ) : Set (Vec (h+1)) :=
  K ∩ {z | z + p • vertical h ∈ K ∧ z + (-p) • vertical h ∈ K}

theorem compact_centers {K : Set (Vec (h+1))} (hK : IsCompact K) (p : ℝ) :
    IsCompact (centers K p) :=
  hK.inter_right ((hK.isClosed.preimage (continuous_id.add continuous_const)).inter
    (hK.isClosed.preimage (continuous_id.add continuous_const)))

theorem mem_centers {z : Vec (h+1)} (hp : 0 ≤ p) :
    z ∈ centers (band Q m r) p ↔ proj h z ∈ Q ∧
      m (proj h z) - r (proj h z) ≤ z 0 - p ∧ z 0 + p ≤ m (proj h z) + r (proj h z) := by
  simp only [centers, mem_inter_iff, mem_ofPred_eq, mem_band, map_add, map_smul, proj_vertical,
    smul_zero, add_zero, Pi.add_apply, Pi.smul_apply, vertical_zero, smul_eq_mul, mul_one, mem_Icc]
  constructor
  · rintro ⟨⟨hx, _⟩, ⟨_, _, hright⟩, _, hleft, _⟩
    exact ⟨hx, by linarith, hright⟩
  · rintro ⟨hx, hl, hr⟩
    exact ⟨⟨hx, by linarith, by linarith⟩, ⟨hx, by linarith, hr⟩, hx, by linarith, by linarith⟩

theorem mid_mem_centers (hp : 0 ≤ p) {x : Vec h} (hx : x ∈ Q) (hr : p ≤ r x) :
    pt x (m x) ∈ centers (band Q m r) p := by
  rw [mem_centers hp, proj_pt, pt_zero]
  exact ⟨hx, by linarith, by linarith⟩

/-- The lower bound on the radius passes to the boundary by compact projection.
The opposite bound follows by taking a midpoint with an interior point. -/
theorem radius_closed (hd : Data Q m r b) (hK : IsCompact (band Q m r))
    (hp : 0 ≤ p) (hi : ∀ x ∈ interior Q, r x = p) : ∀ x ∈ Q, r x = p := by
  have hsub : interior Q ⊆ proj h '' centers (band Q m r) p := by
    intro x hx
    exact ⟨_, mid_mem_centers hp (interior_subset hx) (hi x hx).ge, proj_pt _ _⟩
  have hclosed :=
    ((compact_centers hK p).image (proj h).continuous_of_finiteDimensional).isClosed
  have hfull := closure_minimal hsub hclosed
  rw [hd.body.convex.closure_interior_eq_closure_of_nonempty_interior hd.body.full,
    hd.body.compact.isClosed.closure_eq] at hfull
  intro x hx
  apply le_antisymm
  · obtain ⟨y, hy⟩ := hd.body.full
    have hmid := hd.body.convex.combo_self_interior_mem_interior hx hy
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
    have hconc := (radius_concave hd).2 hx (interior_subset hy)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    rw [smul_eq_mul, smul_eq_mul, hi _ hmid, hi y hy] at hconc
    linarith
  · obtain ⟨z, hz, rfl⟩ := hfull hx
    obtain ⟨_, hleft, hright⟩ := (mem_centers hp).mp hz
    linarith

/-- A convex symmetric set containing zero spans exactly its positive dilates. -/
theorem span_dilate {S : Set (Vec (h+1))} (hv : Convex ℝ S)
    (hs : ∀ z ∈ S, -z ∈ S) (hz : 0 ∈ S) {w : Vec (h+1)}
    (hw : w ∈ Submodule.span ℝ S) : ∃ t : ℝ, 0 < t ∧ ∃ z ∈ S, w = t • z := by
  induction hw using Submodule.span_induction with
  | mem z hm => exact ⟨1, one_pos, z, hm, (one_smul ℝ _).symm⟩
  | zero => exact ⟨1, one_pos, 0, hz, (one_smul ℝ _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, u, hu, rfl⟩ := hx
    obtain ⟨c, hc, v, hv', rfl⟩ := hy
    have hac := add_pos ha hc
    refine ⟨a+c, hac, _, hv hu hv' (div_nonneg ha.le hac.le) (div_nonneg hc.le hac.le)
      (by rw [← add_div, div_self hac.ne']), ?_⟩
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hac.ne', mul_div_cancel₀ _ hac.ne']
  | smul a x _ hx =>
    obtain ⟨t, ht, u, hu, rfl⟩ := hx
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · exact ⟨-a*t, mul_pos (neg_pos.mpr ha) ht, -u, hs _ hu, by simp [smul_smul]⟩
    · exact ⟨1, one_pos, 0, hz, by simp⟩
    · exact ⟨a*t, mul_pos ha ht, u, hu, smul_smul _ _ _⟩

/-- Separate the vertical direction from the span of a symmetric convex graph
by taking a linear functional on the quotient. -/
theorem transverse {S : Set (Vec (h+1))} (hv : Convex ℝ S)
    (hs : ∀ z ∈ S, -z ∈ S) (hz : 0 ∈ S)
    (hgraph : ∀ z ∈ S, proj h z = 0 → z 0 = 0) :
    ∃ l : Vec (h+1) →ₗ[ℝ] ℝ, l (vertical h) = 1 ∧ ∀ z ∈ S, l z = 0 := by
  let P := Submodule.span ℝ S
  have hne : P.mkQ (vertical h) ≠ 0 := by
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    intro he
    obtain ⟨t, ht, z, hmem, heq⟩ := span_dilate hv hs hz he
    have hproj := congrArg (proj h) heq
    rw [proj_vertical, map_smul] at hproj
    have hzero := hgraph z hmem ((smul_eq_zero.mp hproj.symm).resolve_left ht.ne')
    have hcontr := congrFun heq 0
    simp [hzero] at hcontr
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℝ hne
  refine ⟨f.comp P.mkQ, hf, fun z hmem => ?_⟩
  have hz' : P.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero P).mpr (Submodule.subset_span hmem)
  rw [LinearMap.comp_apply, hz', map_zero]

theorem centers_graph (hp : 0 ≤ p) (hr : ∀ x ∈ Q, r x = p) {z : Vec (h+1)} :
    z ∈ centers (band Q m r) p ↔ proj h z ∈ Q ∧ z 0 = m (proj h z) := by
  rw [mem_centers hp]
  constructor
  · rintro ⟨hx, hl, hu⟩
    exact ⟨hx, by linarith [hr _ hx]⟩
  · rintro ⟨hx, he⟩
    exact ⟨hx, by linarith [hr _ hx], by linarith [hr _ hx]⟩

theorem convex_centers (hd : Data Q m r b) (hp : 0 ≤ p) (hr : ∀ x ∈ Q, r x = p) :
    Convex ℝ (centers (band Q m r) p) := by
  intro z hz w hw a c ha hc hac
  obtain ⟨hx, hzx⟩ := (centers_graph hp hr).mp hz
  obtain ⟨hy, hwy⟩ := (centers_graph hp hr).mp hw
  have hxy := hd.body.convex hx hy ha hc hac
  have hplus := hd.plus.2 hx hy ha hc hac
  have hminus := hd.minus.2 hx hy ha hc hac
  simp only [smul_eq_mul, hr _ hx, hr _ hy, hr _ hxy] at hplus hminus
  rw [centers_graph hp hr, map_add, map_smul, map_smul]
  refine ⟨hxy, ?_⟩
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hzx, hwy]
  linarith [congrArg (fun t => t * p) hac]

theorem band_eq_add_centers (hp : 0 ≤ p) (hr : ∀ x ∈ Q, r x = p) :
    band Q m r = addSegment (centers (band Q m r) p) (vertical h) p := by
  ext z
  rw [mem_band]
  constructor
  · rintro ⟨hx, hl, hu⟩
    have hcenter : pt (proj h z) (m (proj h z)) ∈ centers (band Q m r) p :=
      mid_mem_centers hp hx (hr _ hx).ge
    refine ⟨_, hcenter, z 0 - m (proj h z), ⟨by linarith [hr _ hx],
      by linarith [hr _ hx]⟩, ?_⟩
    apply ext <;> simp
  · rintro ⟨w, hw, t, ⟨ht, ht'⟩, rfl⟩
    obtain ⟨hx, hw'⟩ := (centers_graph hp hr).mp hw
    simp only [map_add, map_smul, proj_vertical, smul_zero, add_zero, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, vertical_zero, mul_one, hw', hr _ hx]
    exact ⟨hx, by linarith, by linarith⟩

end Geometry

open Segments.Chord.Geometry

/-- If all the fibers have the same positive half-length, their midpoints form
the compact convex transverse section of a prism. -/
theorem prism_of_const (hd : Data Q m r b) (hK : IsCompact (band Q m r))
    (hp : 0 < p) (hr : ∀ x ∈ Q, r x = p) : Prism (band Q m r) (vertical h) := by
  let S := centers (band Q m r) p
  have hv : Convex ℝ S := convex_centers hd hp.le hr
  have hs : ∀ z ∈ S, -z ∈ S := by
    intro z hz
    obtain ⟨hx, he⟩ := (centers_graph hp.le hr).mp hz
    apply (centers_graph hp.le hr).mpr
    rw [map_neg, Pi.neg_apply, hd.odd _ hx, he]
    exact ⟨(hd.body.symm _).mp hx, rfl⟩
  have hq : (0 : Vec h) ∈ Q := by
    obtain ⟨x, hx⟩ := hd.body.full
    have hx' := interior_subset hx
    have hmid := hd.body.convex hx' ((hd.body.symm _).mp hx')
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    rwa [smul_neg, add_neg_cancel] at hmid
  have hm : m 0 = 0 := by
    have he := hd.odd _ hq
    rw [neg_zero] at he
    linarith
  have hz : 0 ∈ S := (centers_graph hp.le hr).mpr (by simp [hq, hm])
  have hg (z : Vec (h+1)) (hmem : z ∈ S) (he : proj h z = 0) : z 0 = 0 := by
    rw [((centers_graph hp.le hr).mp hmem).2, he, hm]
  obtain ⟨l, hl, hl'⟩ := transverse hv hs hz hg
  exact ⟨S, l, p, compact_centers hK _, hv, hl, hl', hp, band_eq_add_centers hp.le hr⟩

/-- The zero-variance case of the vertical chord comparison in Section 2. -/
theorem prism_of_avg_sq_eq_zero (hd : Data Q m r b) (hb : 0 < b)
    (hK : IsCompact (band Q m r)) (hz : avg Q (fun x => (r x / avg Q r - 1)^2) = 0) :
    Prism (band Q m r) (vertical h) := by
  have hi := radius_interior hd hz
  obtain ⟨x, hx⟩ := hd.body.full
  have hp : 0 < avg Q r := (hb.trans_le (hd.width x (interior_subset hx))).trans_eq (hi x hx)
  exact prism_of_const hd hK hp (radius_closed hd hK hp.le hi)

end Chord
end Segments
