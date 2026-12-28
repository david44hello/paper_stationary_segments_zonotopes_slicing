-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PlanarLossRay
public import Segments.Variance
public import Segments.Marginal
public import Segments.PlanarTheorems
public import Segments.Reverse
public import Segments.ChordStats

@[expose] public section
noncomputable section
namespace Segments
namespace PlanarLoss

set_option autoImplicit false
open MeasureTheory Set

open PlanarVariance Chord.Forward

variable {S : Set Plane} {N : Mat 2} {u v : Plane} {a b : ℝ} {R : Plane → ℝ}

/-- Every point of the isotropic planar body has squared radius at most six. -/
theorem radius_bound (hS : Body S) (hi : cov S = 1) {x : Plane} (hx : x ∈ S) :
    normSq x ≤ 6 := by
  by_cases hp : 0 < normSq x
  · let r := Real.sqrt (normSq x)
    have hr : 0 < r := Real.sqrt_pos.mpr hp
    have hs : r^2 = normSq x := Real.sq_sqrt hp.le
    have hu : UnitDir (r⁻¹ • x) := by
      rw [UnitDir, normSq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      change r⁻¹ * (r⁻¹ * normSq x) = 1
      rw [← hs]
      field_simp
    obtain ⟨T,hT⟩ := support_max hS (r⁻¹ • x)
    have ht := hT.2 (mem_image_of_mem _ hx)
    rw [smul_dotProduct, smul_eq_mul] at ht
    change r⁻¹ * normSq x ≤ T at ht
    have hrt : r ≤ T := by rwa [← hs, sq, inv_mul_cancel_left₀ hr.ne'] at ht
    rw [← hs]
    exact (pow_le_pow_left₀ hr.le hrt 2).trans (marginal S hS hi _ hu _ hT).2.1
  · linarith only [not_lt.mp hp]

/-- Quantitative planar variance bound in terms of the maximum of Q/b.
Here b is the larger eigenvalue and a the smaller one. -/
theorem planar_deficit (hS : Body S) (hi : cov S = 1) (h : Frame u v)
    (hu : N.mulVec u = b • u) (hv : N.mulVec v = a • v)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    ∃ p ∈ S, ∃ V ∈ Icc (3:ℝ) 6, quad N p = b * V ∧
      (∀ x ∈ S, quad N x ≤ quad N p) ∧
      variance S (quad N) ≤ 2 * (N * N).trace - 3/5 * N.trace^2 -
        (b-a)^2 * (6-V)^2 / 15 := by
  obtain ⟨p, hp, hmax⟩ := hS.compact.exists_isMaxOn (hS.full.mono interior_subset)
    (continuous_quad N).continuousOn
  let V := quad N p / b
  have hV : quad N p = b * V := (mul_div_cancel₀ _ hb.ne').symm
  obtain ⟨T,hT⟩ := support_max hS u
  obtain ⟨h3, _, _⟩ := marginal S hS hi _ h.1 T hT
  have htv : T^2 ≤ V := by
    obtain ⟨x,hx,he⟩ := hT.1
    apply le_of_mul_le_mul_left _ hb
    rw [← hV, ← he]
    refine le_trans ?_ (show quad N x ≤ quad N p from hmax hx)
    rw [quad_eq h hu hv]
    exact le_add_of_nonneg_right (mul_nonneg ha (sq_nonneg _))
  have h6 : V ≤ 6 := by
    apply le_of_mul_le_mul_left _ hb
    rw [← hV, quad_eq h hu hv]
    have hr := radius_bound hS hi hp
    rw [normSq_eq h] at hr
    linarith only [mul_le_mul_of_nonneg_left hr hb.le, mul_le_mul_of_nonneg_right hab
      (sq_nonneg (dotProduct v p))]
  refine ⟨p, hp, V, ⟨h3.trans htv,h6⟩, hV, fun _ hx => hmax hx, ?_⟩
  have hgap := same_sign_deficit theorem_1_4 marginal hS hi h hu hv
    (mul_nonneg ha (sub_nonneg.mpr hab)) hT
  have hd : (6-V)^2 ≤ (6-T^2)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr h6) (sub_le_sub_left htv 6) 2
  rw [trace_sq_eq h hu hv, trace_eq h hu hv]
  linarith only [hgap, mul_le_mul_of_nonneg_left hd (sq_nonneg (b-a))]

/-- The least-squares error identity for a normalized width. The mixed
moment is left in a form that can be computed before whitening. -/
theorem error_identity (hS : Body S) (hR : Width S R) (hr : avg S R = 1)
    {m : ℝ} (hq : avg S (quad N) = m) :
    avg S (errorSq N m R) = avg S (fun x => (R x-1)^2) -
      2 * (m - avg S (fun x => R x * quad N x)) + variance S (quad N) := by
  have hc := continuous_quad N
  let Q := quad N
  have he : errorSq N m R = fun x =>
      (R x-1)^2 + (Q x)^2 + 2*(R x * Q x) +
        (-2-2*m)*Q x + (-2*m)*R x + (2*m+m^2) := by
    funext x
    unfold errorSq Q
    ring
  have h1 : IntegrableOn (fun x => (R x-1)^2) S :=
    hR.integrable hS (fun _ r => (r-1)^2) (by fun_prop)
  have h2 : IntegrableOn (fun x => (Q x)^2) S :=
    (hc.pow 2).continuousOn.integrableOn_compact hS.compact
  have h3 : IntegrableOn (fun x => 2*(R x * Q x)) S :=
    hR.integrable hS (fun x r => 2*(r * quad N x)) (by fun_prop)
  have h4 : IntegrableOn (fun x => (-2-2*m)*Q x) S :=
    Integrable.const_mul (hc.continuousOn.integrableOn_compact hS.compact) _
  have h5 : IntegrableOn (fun x => (-2*m)*R x) S :=
    hR.integrable hS (fun _ r => (-2*m)*r) (by fun_prop)
  have h6 : IntegrableOn (fun _ : Plane => 2*m+m^2) S :=
    integrableOn_const hS.compact.measure_lt_top.ne
  have h12 : IntegrableOn (fun x => (R x-1)^2 + (Q x)^2) S := h1.add h2
  have h123 : IntegrableOn (fun x => (R x-1)^2 + (Q x)^2 + 2*(R x * Q x)) S := h12.add h3
  have h1234 : IntegrableOn (fun x => (R x-1)^2 + (Q x)^2 + 2*(R x * Q x) +
      (-2-2*m)*Q x) S := h123.add h4
  rw [he, avg_add (f := fun x => (R x-1)^2 + (Q x)^2 + 2*(R x * Q x) +
    (-2-2*m)*Q x + (-2*m)*R x) (h1234.add h5) h6, avg_add h1234 h5, avg_add h123 h4,
    avg_add h12 h3, avg_add h1 h2, avg_mul S 2, avg_mul S (-2-2*m), avg_mul S (-2*m),
    avg_const hS, hr, variance]
  unfold Q
  rw [hq]
  ring

end PlanarLoss
end Segments
