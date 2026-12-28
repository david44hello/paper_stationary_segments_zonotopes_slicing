-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs
public import Segments.ZonotopeNormalize
public import Segments.ZonotopeAffine

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
namespace Segments

namespace Zono
variable {n m : ℕ}

private theorem eval_continuous :
    Continuous (fun p : (Fin m → Vec n) × Vec m => (matrix p.1).mulVec p.2) := by
  simp only [mulVec]
  fun_prop

private theorem closed_fiber (x : Vec n) (m : ℕ) :
    IsClosed {a : Fin m → Vec n | a ∈ frames n m ∧ x ∈ zonotope a} := by
  let C := (frames n m ×ˢ cube m) ∩
    {p : (Fin m → Vec n) × Vec m | (matrix p.1).mulVec p.2 = x}
  have hc : IsCompact C := ((compact_frames n m).prod
    (show IsCompact (cube m) from isCompact_Icc)).inter_right
      (isClosed_eq eval_continuous continuous_const)
  have he : Prod.fst '' C = {a : Fin m → Vec n | a ∈ frames n m ∧ x ∈ zonotope a} := by
    ext a
    simp only [C, Set.mem_image, Prod.exists, Set.mem_inter_iff, Set.mem_prod,
      Set.mem_ofPred_eq, image_cube, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨b, c, ⟨⟨hb, hc⟩, he⟩, rfl⟩
      exact ⟨hb, c, hc, he⟩
    · rintro ⟨ha, c, hc, he⟩
      exact ⟨a, c, ⟨⟨ha, hc⟩, he⟩, rfl⟩
  rw [← he]
  exact (hc.image continuous_fst).isClosed

/-- An interior point has a representation using strict cube inequalities. -/
private theorem lift_interior {x : Vec n} {a : Fin m → Vec n}
    (hx : x ∈ interior (zonotope a)) :
    ∃ c : Vec m, cube m ∈ 𝓝 c ∧ (matrix a).mulVec c = x := by
  have ht : ∀ᶠ t : ℝ in 𝓝 1, t • x ∈ zonotope a :=
    (continuous_id.smul (continuous_const (y := x))).continuousAt
      (by simpa using mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨t, htx, ht1⟩ := ((ht.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (1 : ℝ)) (a := 1))).exists
  change 1 < t at ht1
  have ht0 : 0 < t := by linarith
  rw [image_cube] at htx
  obtain ⟨c, hc, hcx⟩ := htx
  refine ⟨t⁻¹ • c, ?_, ?_⟩
  · rw [cube, ← Set.pi_univ_Icc]
    apply set_pi_mem_nhds (Set.finite_univ)
    intro i _
    have hi := mem_cube.mp hc i
    simp only [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
    exact Icc_mem_nhds ((lt_div_iff₀ ht0).mpr (by linarith [hi.1]))
      ((div_lt_iff₀ ht0).mpr (by linarith [hi.2]))
  · rw [Matrix.mulVec_smul, ← Matrix.mulVecLin_apply, hcx, inv_smul_smul₀ ht0.ne']

private theorem eventually_mem {x : Vec n} {a : Fin m → Vec n}
    (hx : x ∈ interior (zonotope a)) :
    ∀ᶠ b in 𝓝[frames n m] a, x ∈ zonotope b := by
  obtain ⟨c, hc, hcx⟩ := lift_interior hx
  -- Correct the coefficients by the transpose, a right inverse on the frame set.
  let g := fun b : Fin m → Vec n =>
    c + (matrix b).transpose.mulVec (x - (matrix b).mulVec c)
  have hg : Continuous g := by
    apply continuous_pi
    intro i
    simp only [g, Pi.add_apply, Matrix.mulVec, dotProduct, matrix, Matrix.transpose_apply,
      Matrix.of_apply, Pi.sub_apply]
    fun_prop
  have hga : g a = c := by simp [g, hcx]
  have hev : ∀ᶠ b in 𝓝 a, g b ∈ cube m := hg.continuousAt (hga.symm ▸ hc)
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with b hb hb'
  rw [image_cube]
  refine ⟨g b, hb, ?_⟩
  rw [Matrix.mulVecLin_apply]
  unfold g
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec,
    (show matrix b * (matrix b).transpose = 1 from hb'), Matrix.one_mulVec, add_sub_cancel]

/-- The indicators converge off the limiting frontier. A single compact image
of the frames times the cube supplies a dominating function. -/
theorem integral_cont (f : Vec n → ℝ) (hf : Continuous f) :
    ContinuousOn (fun a : Fin m → Vec n => ∫ x in zonotope a, f x) (frames n m) := by
  let D := (fun p : (Fin m → Vec n) × Vec m => (matrix p.1).mulVec p.2) ''
    (frames n m ×ˢ cube m)
  have hc : IsCompact D := ((compact_frames n m).prod
    (show IsCompact (cube m) from isCompact_Icc)).image eval_continuous
  have hsub (a : Fin m → Vec n) (ha : a ∈ frames n m) : zonotope a ⊆ D := by
    rw [image_cube]
    rintro _ ⟨c, h, rfl⟩
    exact ⟨(a,c), ⟨ha,h⟩, rfl⟩
  intro a ha
  let F := fun b : Fin m → Vec n => (zonotope b).indicator f
  simp_rw [← integral_indicator (compact _).measurableSet]
  apply continuousWithinAt_of_dominated (F := F) (bound := D.indicator (fun x => ‖f x‖))
  · exact Eventually.of_forall fun b =>
      hf.aestronglyMeasurable.indicator (compact b).measurableSet
  · filter_upwards [self_mem_nhdsWithin] with b hb
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ zonotope b
    · simp [F, hx, hsub b hb hx]
    · simp only [F, Set.indicator_of_notMem hx, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
  · exact (integrable_indicator_iff hc.measurableSet).mpr (hf.norm.continuousOn.integrableOn_compact hc)
  · have hne : ∀ᵐ x ∂volume, x ∉ frontier (zonotope a) := by
      rw [ae_iff]
      simpa using (convex a).addHaar_frontier volume
    filter_upwards [hne] with x hx
    have hev : ∀ᶠ b in 𝓝[frames n m] a, F b x = F a x := by
      by_cases h : x ∈ zonotope a
      · have hi : x ∈ interior (zonotope a) := by
          by_contra hn
          exact hx ⟨subset_closure h, hn⟩
        filter_upwards [eventually_mem hi] with b hb
        simp [F, h, hb]
      · have ho := (closed_fiber x m).isOpen_compl.mem_nhds
          (show a ∈ {b : Fin m → Vec n | b ∈ frames n m ∧ x ∈ zonotope b}ᶜ from fun h' => h h'.2)
        filter_upwards [mem_nhdsWithin_of_mem_nhds ho, self_mem_nhdsWithin] with b hb hb'
        have hh : x ∉ zonotope b := fun h' => hb ⟨hb', h'⟩
        simp [F, h, hh]
    exact tendsto_const_nhds.congr' (hev.mono fun _ he => he.symm)

theorem iso_cont (n m : ℕ) :
    ContinuousOn (fun a : Fin m → Vec n => iso (zonotope a)) (frames n m) := by
  have hv : ContinuousOn (fun a : Fin m → Vec n => volume.real (zonotope a)) (frames n m) := by
    simpa using integral_cont (m := m) (fun _ : Vec n => (1 : ℝ)) continuous_const
  have hp : ∀ a ∈ frames n m, volume.real (zonotope a) ≠ 0 :=
    fun _ h => (vol_pos (span_frame h)).ne'
  have hc : ContinuousOn (fun a : Fin m → Vec n => cov (zonotope a)) (frames n m) := by
    intro a ha
    apply continuousWithinAt_pi.mpr
    intro i
    apply continuousWithinAt_pi.mpr
    intro j
    exact ((integral_cont (m := m) _ ((continuous_apply i).mul (continuous_apply j))).div hv hp) a ha
  intro a ha
  have hd := (continuous_id' (X := Mat n)).matrix_det.continuousAt.comp_continuousWithinAt
    (hc a ha)
  exact (continuousWithinAt_const.mul hd).div ((hv a ha).pow 2) (pow_ne_zero 2 (hp a ha))

/-- Global maximality for a fixed length, including lists with repeated or zero columns. -/
def Maximizes (a : Fin m → Vec n) : Prop :=
  ∀ d : Fin m → Vec n, Submodule.span ℝ (range d) = ⊤ → iso (zonotope d) ≤ iso (zonotope a)

theorem attain {a : Fin m → Vec n} (ha : Submodule.span ℝ (range a) = ⊤) :
    ∃ z : Fin m → Vec n, Submodule.span ℝ (range z) = ⊤ ∧ Maximizes z := by
  obtain ⟨A, hA⟩ := normalize ha
  obtain ⟨z, hz, hmax⟩ := (compact_frames n m).exists_isMaxOn ⟨_, hA⟩ (iso_cont n m)
  refine ⟨z, span_frame hz, ?_⟩
  intro d hd
  obtain ⟨T, hT⟩ := normalize hd
  have he : zonotope (T ∘ d) = T '' zonotope d := (image T.toLinearMap d).symm
  have h : iso (zonotope (T ∘ d)) ≤ iso (zonotope z) := hmax hT
  rwa [he, iso_linear T (compact d)] at h

end Zono

end Segments
