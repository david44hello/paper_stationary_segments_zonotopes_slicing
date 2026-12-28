-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.ChordDefs

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
namespace Segments
namespace Chord

set_option autoImplicit false

variable {h : ℕ}

namespace Geometry

/-- Quotient by the vertical line, with its linear structure. -/
def proj (h : ℕ) : Vec (h+1) →ₗ[ℝ] Vec h where
  toFun z := z ∘ Fin.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pt (x : Vec h) (u : ℝ) : Vec (h+1) := Fin.cons (α := fun _ => ℝ) u x

@[simp] theorem pt_zero (x : Vec h) (u : ℝ) : pt x u 0 = u := rfl

@[simp] theorem proj_pt (x : Vec h) (u : ℝ) : proj h (pt x u) = x := by
  funext i
  exact Fin.cons_succ (α := fun _ => ℝ) u x i

theorem ext {z w : Vec (h+1)} (hproj : proj h z = proj h w) (hzero : z 0 = w 0) :
    z = w := by
  funext i
  cases i using Fin.cases with
  | zero => exact hzero
  | succ j => exact congrFun hproj j

@[simp] theorem pt_proj (z : Vec (h+1)) : pt (proj h z) (z 0) = z :=
  ext (proj_pt _ _) rfl

@[simp] theorem proj_vertical (h : ℕ) : proj h (vertical h) = 0 := by
  funext i
  exact Pi.single_eq_of_ne (Fin.succ_ne_zero i) (1 : ℝ)

@[simp] theorem vertical_zero (h : ℕ) : vertical h 0 = 1 := Pi.single_eq_same _ _

theorem pt_move (z : Vec (h+1)) (t : ℝ) :
    pt (proj h z) (z 0 + t) = z + t • vertical h := by
  apply ext <;> simp

theorem mem_band {Q : Set (Vec h)} {m r : Vec h → ℝ} {z : Vec (h+1)} :
    z ∈ band Q m r ↔ proj h z ∈ Q ∧
      z 0 ∈ Icc (m (proj h z) - r (proj h z)) (m (proj h z) + r (proj h z)) := Iff.rfl

variable {V : Set (Vec (h+1))} {b : ℝ}

theorem base_eq (V : Set (Vec (h+1))) : base V = proj h '' V := rfl

theorem base_add (hb : 0 ≤ b) :
    base (addSegment V (vertical h) b) = base V := by
  rw [base_eq, base_eq]
  ext x
  constructor
  · rintro ⟨_, ⟨z, hz, t, _, rfl⟩, rfl⟩
    exact ⟨z, hz, by simp⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, ⟨z, hz, 0, ⟨neg_nonpos.mpr hb, hb⟩, by simp⟩, rfl⟩

theorem body_base (hc : IsCompact V) (hv : Convex ℝ V) (hs : ∀ z, z ∈ V ↔ -z ∈ V)
    (hb : 0 ≤ b) (hf : (interior (addSegment V (vertical h) b)).Nonempty) :
    Body (base V) := by
  have hneg : ∀ x ∈ base V, -x ∈ base V := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨-z, (hs z).mp hz, map_neg (proj h) z⟩
  refine ⟨hc.image (proj h).continuous_of_finiteDimensional, hv.linear_image (proj h),
    fun x => ⟨hneg x, fun hx => neg_neg x ▸ hneg (-x) hx⟩, ?_⟩
  rw [← base_add hb, base_eq]
  have ho := (proj h).isOpenMap_of_finiteDimensional (fun x => ⟨pt x 0, proj_pt x 0⟩)
  exact (hf.image (proj h)).mono (ho.image_interior_subset _)

/-- Attained upper endpoints. The zero extension is Borel since the superlevel
sets restricted to the base are compact projections. -/
theorem upper (hc : IsCompact V) :
    ∃ u : Vec h → ℝ, (∀ x ∈ base V, pt x (u x) ∈ V) ∧
      (∀ z ∈ V, z 0 ≤ u (proj h z)) ∧ Measurable u ∧ (∀ x ∉ base V, u x = 0) := by
  classical
  have hp := (proj h).continuous_of_finiteDimensional
  have hz : Continuous (fun z : Vec (h+1) => z 0) := continuous_apply _
  have hmax (x : Vec h) (hx : x ∈ base V) :
      ∃ a : ℝ, pt x a ∈ V ∧ ∀ z ∈ V, proj h z = x → z 0 ≤ a := by
    have hne : (V ∩ {z | proj h z = x}).Nonempty := by
      obtain ⟨z, hmem, he⟩ := hx
      exact ⟨z, hmem, he⟩
    obtain ⟨w, ⟨hw, he⟩, hm⟩ :=
      (hc.inter_right (isClosed_eq hp continuous_const)).exists_isMaxOn hne hz.continuousOn
    change proj h w = x at he
    exact ⟨w 0, by rw [← he, pt_proj]; exact hw, fun z hmem heq => hm ⟨hmem, heq⟩⟩
  let u (x : Vec h) : ℝ := if hx : x ∈ base V then (hmax x hx).choose else 0
  have hu (x : Vec h) (hx : x ∈ base V) : pt x (u x) ∈ V := by
    rw [show u x = _ from dite_eq_left hx]
    exact (hmax x hx).choose_spec.1
  have hle (z : Vec (h+1)) (hmem : z ∈ V) : z 0 ≤ u (proj h z) := by
    have hx : proj h z ∈ base V := ⟨z, hmem, rfl⟩
    simp only [u, dite_eq_left hx]
    exact (hmax _ hx).choose_spec.2 z hmem rfl
  have hsc : UpperSemicontinuousOn u (base V) := by
    intro x _
    change UpperSemicontinuousWithinAt u (base V) x
    rw [upperSemicontinuousWithinAt_iff]
    intro a ha
    let F := proj h '' (V ∩ {z : Vec (h+1) | a ≤ z 0})
    have hf : IsClosed F := ((hc.inter_right (isClosed_le continuous_const hz)).image hp).isClosed
    have hnot : x ∉ F := by
      rintro ⟨z, ⟨hmem, hz'⟩, he⟩
      exact ha.not_ge (he ▸ le_trans hz' (hle z hmem))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hf.isOpen_compl.mem_nhds hnot),
      self_mem_nhdsWithin] with y hy hy'
    exact lt_of_not_ge fun h => hy ⟨pt y (u y), ⟨hu y hy', h⟩, proj_pt _ _⟩
  have hout (x : Vec h) (hx : x ∉ base V) : u x = 0 := dite_eq_right hx
  refine ⟨u, hu, hle, ?_, hout⟩
  refine measurable_of_restrict_of_restrict_compl (s := base V)
    (hc.image hp).measurableSet (upperSemicontinuous_restrict_iff.mpr hsc).measurable ?_
  rw [show (base V)ᶜ.domRestrict u = fun _ => (0 : ℝ) from funext fun x => hout x x.property]
  exact measurable_const

variable {u : Vec h → ℝ}

theorem concave_upper (hv : Convex ℝ V) (hu : ∀ x ∈ base V, pt x (u x) ∈ V)
    (hle : ∀ z ∈ V, z 0 ≤ u (proj h z)) : ConcaveOn ℝ (base V) u := by
  refine ⟨hv.linear_image (proj h), ?_⟩
  intro x hx y hy a c ha hc hac
  simpa only [map_add, map_smul, proj_pt, Pi.add_apply, Pi.smul_apply, pt_zero]
    using hle _ (hv (hu x hx) (hu y hy) ha hc hac)

theorem reflect (hQ : Body (base V)) (hu : ConcaveOn ℝ (base V) u) :
    ConcaveOn ℝ (base V) (fun x => u (-x)) := by
  refine ⟨hQ.convex, ?_⟩
  intro x hx y hy a c ha hc hac
  simpa only [smul_neg, ← neg_add] using
    hu.2 ((hQ.symm x).mp hx) ((hQ.symm y).mp hy) ha hc hac

theorem chord (hv : Convex ℝ V) (hs : ∀ z, z ∈ V ↔ -z ∈ V) (hQ : Body (base V))
    (hu : ∀ x ∈ base V, pt x (u x) ∈ V) (hle : ∀ z ∈ V, z 0 ≤ u (proj h z))
    (x : Vec h) (hx : x ∈ base V) :
    -u (-x) ≤ u x ∧ ∀ a ∈ Icc (-u (-x)) (u x), pt x a ∈ V := by
  have hlo : pt x (-u (-x)) ∈ V := by
    rw [show pt x (-u (-x)) = -pt (-x) (u (-x)) from ext (by simp) (by simp)]
    exact (hs _).mp (hu _ ((hQ.symm x).mp hx))
  have hconv : Convex ℝ {a : ℝ | pt x a ∈ V} := by
    intro s hs' t ht a c ha hc hac
    change pt x _ ∈ V
    rw [show pt x (a • s + c • t) = a • pt x s + c • pt x t by
      apply ext
      · simp only [proj_pt, map_add, map_smul, ← add_smul, hac, one_smul]
      · simp]
    exact hv hs' ht ha hc hac
  exact ⟨by simpa using hle _ hlo, fun _ ha => hconv.ordConnected.out hlo (hu _ hx) ha⟩

/-- Adding a vertical segment expands each endpoint by the same amount,
also when the original fiber consists of just one point. -/
theorem moving (hv : Convex ℝ V) (hs : ∀ z, z ∈ V ↔ -z ∈ V) (hQ : Body (base V))
    (hu : ∀ x ∈ base V, pt x (u x) ∈ V) (hle : ∀ z ∈ V, z 0 ≤ u (proj h z))
    (m r : Vec h → ℝ) (hplus : ∀ x ∈ base V, r x + m x = u x + b)
    (hminus : ∀ x ∈ base V, r x - m x = u (-x) + b)
    (t : ℝ) (ht : 0 ≤ t) :
    addSegment V (vertical h) t = band (base V) m (fun x => r x + (t-b)) := by
  ext z
  rw [mem_band]
  constructor
  · rintro ⟨v, hv', s, ⟨hsl, hsr⟩, rfl⟩
    have hx : proj h v ∈ base V := ⟨v, hv', rfl⟩
    have hlo := hle _ ((hs v).mp hv')
    rw [map_neg, Pi.neg_apply] at hlo
    simp only [map_add, map_smul, proj_vertical, smul_zero, add_zero, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, vertical_zero, mul_one, mem_Icc]
    exact ⟨hx, by linarith [hminus _ hx], by linarith [hle v hv', hplus _ hx]⟩
  · rintro ⟨hx, hl, hr⟩
    obtain ⟨hlow, hseg⟩ := chord hv hs hQ hu hle _ hx
    let a := max (-u (-(proj h z))) (z 0 - t)
    have ha : a ∈ Icc (-u (-(proj h z))) (u (proj h z)) :=
      ⟨le_max_left _ _, max_le hlow (by linarith [hplus _ hx])⟩
    have hupp : a ≤ z 0 + t := max_le (by linarith [hminus _ hx]) (by linarith)
    have hdown : z 0 - t ≤ a := le_max_right _ _
    refine ⟨_, hseg _ ha, z 0 - a, ⟨by linarith, by linarith⟩, ?_⟩
    apply ext
    · simp
    · simp

end Geometry

open Segments.Chord.Geometry

/-- The vertical chord profiles, with both profiles extended by zero off the base. -/
theorem exists_data_zero_off (V : Set (Vec (h+1))) (b : ℝ) (hc : IsCompact V)
    (hv : Convex ℝ V) (hs : ∀ z, z ∈ V ↔ -z ∈ V) (hb : 0 < b)
    (hf : (interior (addSegment V (vertical h) b)).Nonempty) :
    ∃ m r, Data (base V) m r b ∧ (∀ x ∉ base V, m x = 0 ∧ r x = 0) ∧
      (∀ t : ℝ, 0 ≤ t → addSegment V (vertical h) t =
        band (base V) m (fun x => r x + (t-b))) ∧
      base (addSegment V (vertical h) b) = base V := by
  classical
  have hQ := body_base hc hv hs hb.le hf
  obtain ⟨u, hu, hle, hmeas, hout⟩ := upper hc
  let m (x : Vec h) := (u x - u (-x)) / 2
  let r := (base V).indicator (fun x => (u x + u (-x)) / 2 + b)
  have hr (x : Vec h) (hx : x ∈ base V) : r x = (u x + u (-x)) / 2 + b :=
    indicator_of_mem hx _
  have hp (x : Vec h) (hx : x ∈ base V) : r x + m x = u x + b := by
    rw [hr _ hx]
    dsimp [m]
    ring
  have hn (x : Vec h) (hx : x ∈ base V) : r x - m x = u (-x) + b := by
    rw [hr _ hx]
    dsimp [m]
    ring
  have hconc := concave_upper hv hu hle
  have hmneg : Measurable (fun x => u (-x)) := hmeas.comp measurable_neg
  refine ⟨m, r, ?_, ?_, moving hv hs hQ hu hle m r hp hn, base_add hb.le⟩
  · refine ⟨hQ, ?_, (hconc.add_const b).congr (fun x hx => (hp x hx).symm),
      ((reflect hQ hconc).add_const b).congr (fun x hx => (hn x hx).symm),
      ?_, ?_, (hmeas.sub hmneg).div_const _, ?_, ?_⟩
    · intro x hx
      linarith [(chord hv hs hQ hu hle x hx).1, hp x hx, hn x hx]
    · intro x hx
      rw [hr _ ((hQ.symm x).mp hx), hr x hx, neg_neg, add_comm (u x)]
    · intro x _
      dsimp [m]
      rw [neg_neg]
      ring
    · exact (((hmeas.add hmneg).div_const _).add_const b).indicator hQ.compact.measurableSet
    · obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (continuous_apply 0).continuousOn
      have hbnd (x : Vec h) (hx : x ∈ base V) : -C ≤ u x ∧ u x ≤ C := by
        simpa only [Real.norm_eq_abs, pt_zero, abs_le] using hC _ (hu x hx)
      refine ⟨C + b, fun x hx => ?_⟩
      obtain ⟨hl, hr'⟩ := hbnd x hx
      obtain ⟨hl', hr''⟩ := hbnd _ ((hQ.symm x).mp hx)
      rw [abs_le, abs_le]
      constructor <;> constructor <;> linarith [hp x hx, hn x hx]
  · intro x hx
    have hx' := mt (hQ.symm x).mpr hx
    exact ⟨by simp [m, hout x hx, hout _ hx'], indicator_of_notMem hx _⟩

/-- Vertical chords for the whole family of segment additions in Section 2. -/
theorem exists_data (V : Set (Vec (h+1))) (b : ℝ) (hc : IsCompact V)
    (hv : Convex ℝ V) (hs : ∀ z, z ∈ V ↔ -z ∈ V) (hb : 0 < b)
    (hf : (interior (addSegment V (vertical h) b)).Nonempty) :
    ∃ m r, Data (base V) m r b ∧
      (∀ t : ℝ, 0 ≤ t → addSegment V (vertical h) t =
        band (base V) m (fun x => r x + (t-b))) ∧
      base (addSegment V (vertical h) b) = base V := by
  obtain ⟨m, r, hd, _, ht⟩ := exists_data_zero_off V b hc hv hs hb hf
  exact ⟨m, r, hd, ht⟩

end Chord
end Segments
