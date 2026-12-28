-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.IsotropicBox
public import Segments.Graph
public import Segments.Invariant
public import Segments.Marginal
public import Segments.Strip
public import Segments.Tents
public import Segments.Variation

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace GraphMoment

theorem extend_equality {g f : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (hf : Continuous f) (he : ∀ x ∈ Ioo (-1 : ℝ) 1, g x = f x) :
    ∀ x ∈ Icc (-1 : ℝ) 1, g x = f x := by
  have h : EqOn g f (Ioo (-1 : ℝ) 1) := fun _ hx => he _ hx
  exact fun _ hx => h.of_subset_closure hg hf.continuousOn Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]) hx

theorem box_of_zero {g : ℝ → ℝ} {S : Set Plane} (hS : Strip S g)
    (hc : ContinuousOn g (Icc (-1 : ℝ) 1)) (hg : 0 < g 0) (ht : TentOrEndpoints g) :
    Parallelepiped S := by
  apply parallelepiped_of_tent_or_affine_strip hS
  rcases ht with ⟨s, hs, c, hcn, he⟩ | ⟨a,b,_,_,he⟩
  · have hcp : 0 < c := lt_of_le_of_ne hcn (by
      intro h
      have hz := he 0 (by norm_num)
      rw [← h, zero_mul] at hz
      exact hg.ne' hz)
    refine Or.inl ⟨s,c,hs.1,hs.2,hcp,?_⟩
    have h := extend_equality (f := fun x => c * tent s x) hc (continuous_const.mul (continuous_tent s)) he
    simpa only [tent, ite_eq_right hs.1.ne', ite_eq_right hs.2.ne] using h
  · refine Or.inr ⟨hg,(b-a)/2,?_⟩
    apply extend_equality hc (by fun_prop)
    intro x hx
    rw [he x hx, he 0 (by norm_num)]
    simp only [tent_neg_one, tent_one]
    ring

theorem para_back {K : Set Plane} {A : Plane ≃ₗ[ℝ] Plane} (hp : Parallelepiped (A '' K)) :
    Parallelepiped K := by
  obtain ⟨B,hB⟩ := hp
  refine ⟨B.trans A.symm, ?_⟩
  have h : A.symm '' (A '' K) = K := by ext; simp
  rw [← h, hB, image_image]
  rfl

end GraphMoment

/-- Theorem 1.4 given nonnegativity of the five-tent expression. The signed
first variation, representation by positive tent mixtures and equality
analysis are proved here, including endpoint atoms. -/
theorem planar_mixed_of_polar (hnn : PolarNonneg) : PlanarMixed := by
  intro K hK hcov u hu
  obtain ⟨A,c,g,hc,hA,hg,hgc,hgn,hg0,hS⟩ := graph_normalization hK u hu
  obtain ⟨ν,hfin,hν,he⟩ := exists_tent_measure hg hgc hgn
  obtain ⟨hgap,hzero⟩ := planarGap_of_mixture (g := g) (ν := ν) hnn polarStrict
    (mem_ae_iff.mpr hν) (fun x hx => he x (Ioo_subset_Icc_self hx))
  have hD : 0 < polarM1 0 g := by
    have harea := GraphMoment.area (hK.linear_image A).compact hS hgc hgn
    linarith only [harea, (hK.linear_image A).vol_pos]
  have hdet := GraphMoment.det_image_pos hK hcov A
  have hcoef : 0 < (polarM1 0 g)^3 * c^2 * (cov (A '' K)).det := by positivity
  have hid := GraphMoment.gap_identity hK hcov hu A hA hS hgc hgn
  refine ⟨?_, ?_, fun h => Square.mixed_eq hK hcov h hu⟩
  · rw [hid] at hgap
    have hb := nonneg_of_mul_nonneg_right hgap hcoef
    linarith only [hb]
  · intro hm
    rw [hm] at hid
    norm_num at hid
    exact Square.of_parallelepiped hcov (GraphMoment.para_back (A := A)
      (GraphMoment.box_of_zero hS hgc hg0 (hzero.mp hid)))

/-- Theorem 1.3, including its radial specialization, depends only on the
same five-tent inequality as the directional mixed moment. -/
theorem planar_variance_of_polar (hnn : PolarNonneg) :
    PlanarVariance ∧ ∀ K : Set Plane, Body K → cov K = 1 →
      variance K normSq ≤ 8/5 ∧ (variance K normSq = 8/5 ↔ Square K) :=
  ⟨planar_variance (planar_mixed_of_polar hnn) marginal,
   PlanarVariance.radial (planar_mixed_of_polar hnn)⟩

end Segments
