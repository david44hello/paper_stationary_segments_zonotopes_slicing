-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs
public import Segments.ZonotopeCube
public import Segments.ZonotopePrism
public import Segments.ZonotopeShift

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
namespace Segments

namespace Zono
variable {h : ℕ}

def cylinder (Q : Set (Vec h)) : Set (Vec (h+1)) :=
  {x | x 0 ∈ Icc (-1 : ℝ) 1 ∧ (x ∘ Fin.succ) ∈ Q}

private theorem integral_cylinder (Q : Set (Vec h)) (f : ℝ → ℝ) (g : Vec h → ℝ) :
    (∫ x in cylinder Q, f (x 0) * g (x ∘ Fin.succ)) =
      (∫ t in Icc (-1 : ℝ) 1, f t) * ∫ y in Q, g y := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (h+1) => ℝ) 0
  have hE : MeasurePreserving E volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (h+1) => ℝ) 0
  have H := hE.setIntegral_preimage_emb E.measurableEmbedding
    (fun p => f p.1 * g p.2) (Icc (-1 : ℝ) 1 ×ˢ Q)
  exact H.trans (setIntegral_prod_mul f g _ _ (μ := volume) (ν := volume))

theorem volume_cylinder (Q : Set (Vec h)) :
    volume.real (cylinder Q) = 2 * volume.real Q := by
  have H := integral_cylinder Q (fun _ => 1) (fun _ => 1)
  norm_num [Real.volume_real_Icc] at H
  exact H

private theorem cylinder_lower (Q : Set (Vec h)) :
    (cov (cylinder Q)).submatrix Fin.succ Fin.succ = cov Q := by
  ext i j
  have H := integral_cylinder Q (fun _ => 1) (fun y => y i * y j)
  norm_num [Real.volume_real_Icc, Function.comp] at H
  rw [Matrix.submatrix_apply, cov, Matrix.of_apply, avg, volume_cylinder, H,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rfl

private theorem cylinder_cross (Q : Set (Vec h)) (i : Fin h) :
    cov (cylinder Q) i.succ 0 = 0 := by
  have H := integral_cylinder Q (fun t => t) (fun y => y i)
  simp only [one_moment, zero_mul, Function.comp_apply, mul_comm] at H
  simp [cov, avg, H]

private theorem cylinder_first {Q : Set (Vec h)} (hp : volume.real Q ≠ 0) :
    cov (cylinder Q) 0 0 = 1/3 := by
  have H := integral_cylinder Q (fun t => t*t) (fun _ => 1)
  simp only [two_moment, mul_one, setIntegral_const, smul_eq_mul] at H
  rw [cov, Matrix.of_apply, avg, H, volume_cylinder]
  field_simp

theorem iso_cylinder (Q : Set (Vec h)) : iso (cylinder Q) = iso Q := by
  by_cases hp : volume.real Q = 0
  · simp [iso, volume_cylinder, hp]
  have hd : (cov (cylinder Q)).det = 1/3 * (cov Q).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp [cylinder_cross, cylinder_first hp, cylinder_lower]
  rw [iso, iso, hd, volume_cylinder, pow_succ]
  ring

theorem straighten {K : Set (Vec (h+1))} {e : Vec (h+1)}
    {B : Matrix (Fin h) (Fin (h+1)) ℝ} (hp : Prism K e) (p : Projection e B) :
    ∃ A : Vec (h+1) ≃ₗ[ℝ] Vec (h+1), A '' K = cylinder (B.mulVec '' K) := by
  obtain ⟨L,hL⟩ := prism_coordinates hp p
  refine ⟨L.trans (coords h).symm, (coords h).injective.image_injective ?_⟩
  rw [Set.image_image]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [hL]
  change _ = coords h '' ((coords h) ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ (B.mulVec '' K)))
  rw [Set.image_preimage_eq _ (coords h).surjective]

/-- Prism equality for arbitrary oblique prisms, without stationarity,
symmetry, a volume threshold, or nondegeneracy requirements. -/
theorem iso_prism {K : Set (Vec (h+1))} {e : Vec (h+1)}
    {B : Matrix (Fin h) (Fin (h+1)) ℝ} (hp : Prism K e) (p : Projection e B) :
    iso K = iso (B.mulVec '' K) := by
  obtain ⟨A, hA⟩ := straighten hp p
  have hc : IsCompact K := by
    obtain ⟨S, l, b, hs, _, _, _, _, rfl⟩ := hp
    exact compact_segment hs e b
  rw [← iso_linear A hc, hA, iso_cylinder]

end Zono

/-- The prism branch of the comparison follows from the geometric definition. -/
theorem stationaryComparison_of_strict
    (strict : ∀ {h : ℕ}, 2 ≤ h → ∀ (V : Set (Vec (h + 1))) (e : Vec (h + 1)) (b : ℝ),
      IsCompact V → Convex ℝ V → (∀ x, x ∈ V ↔ -x ∈ V) → normSq e = 1 → 0 < b →
      (interior (addSegment V e b)).Nonempty →
      HasDerivAt (fun t => iso (addSegment V e t)) 0 b →
      volume.real V ≤ 6 / ((h : ℝ) + 7) * volume.real (addSegment V e b) →
      ∀ B : Matrix (Fin h) (Fin (h+1)) ℝ, Projection e B →
        let K := addSegment V e b
        ¬ Prism K e → iso K < iso (B.mulVec '' K)) : StationaryComparison := by
  intro h hh V e b hk hv hs he hb hi hd hm B p
  exact ⟨fun hp => Zono.iso_prism hp p, strict hh V e b hk hv hs he hb hi hd hm B p⟩

end Segments
