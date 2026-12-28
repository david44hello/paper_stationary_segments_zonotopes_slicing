-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Centered
public import Segments.Berwald
public import Segments.Reverse
public import Segments.Spectral

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace Chord.Stats
open Forward
variable {h : ℕ} {Q : Set (Vec h)} {m r : Vec h → ℝ} {b δ : ℝ}

theorem measurable_R (hd : Data Q m r b) : Measurable (R Q r) :=
  hd.measurable_r.div_const _

theorem R_bound (hd : Data Q m r b) :
    ∃ C : ℝ, ∀ x ∈ Q, |R Q r x| ≤ C := by
  obtain ⟨C,hC⟩ := hd.bounded
  refine ⟨C/|avg Q r|, fun x hx => ?_⟩
  rw [R, abs_div]
  exact div_le_div_of_nonneg_right (hC x hx).2 (abs_nonneg _)

theorem reverse (hh : 2 ≤ h) (hp : Published.VarianceBound)
    (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r)) (hi : cov (band Q m r) = 1) :
    let J := (1 : Mat h) - (cov Q)⁻¹
    (J*J).trace + High.η h * J.trace^2 ≤ High.K h * z Q r :=
  Reverse.trace_bound hh hd.body hp (measurable_R hd) (R_bound hd)
    (mean hb hd) (horizontal hd hb hK hi)

theorem residual_measurable (hd : Data Q m r b) (δ : ℝ) : Measurable (residual Q r δ) :=
  measurable_const.add (((measurable_R hd).sub measurable_const).div_const _)

theorem residual_nonneg (hd : ∀ x ∈ Q, 1-δ ≤ R Q r x) (hp : 0 < δ) :
    ∀ x ∈ Q, 0 ≤ residual Q r δ x := by
  intro x hx
  unfold residual
  field_simp
  linarith [hd x hx]

theorem residual_concave (hd : Data Q m r b) (hb : 0 < b) (hp : 0 < δ) :
    ConcaveOn ℝ Q (residual Q r δ) := by
  have hr := (Geometry.radius_concave hd).smul (inv_nonneg.mpr (avg_r_pos hb hd).le)
  have hf := (hr.sub (convexOn_const (1:ℝ) hd.body.convex)).smul (inv_nonneg.mpr hp.le)
  refine ((concaveOn_const (1:ℝ) hd.body.convex).add hf).congr ?_
  intro x _
  simp only [Pi.add_apply, smul_eq_mul, Pi.sub_apply, residual, R, div_eq_inv_mul]

theorem residual_mean (hd : Data Q m r b) (hb : 0 < b) (δ : ℝ) :
    avg Q (residual Q r δ) = 1 := by
  have h := cubic hd hb 1 δ⁻¹ 0 0
  have he : residual Q r δ = (fun x =>
      1 + δ⁻¹*(R Q r x-1) + 0*(R Q r x-1)^2 + 0*(R Q r x-1)^3) := by
    funext x
    simp [residual, div_eq_inv_mul]
  rw [he, h]
  ring

theorem residual_variance (Q : Set (Vec h)) (r : Vec h → ℝ) (δ : ℝ) :
    avg Q (fun x => (residual Q r δ x - 1)^2) = z Q r / δ^2 := by
  simp only [residual, add_sub_cancel_left, div_pow, avg, integral_div, z]
  ring

theorem residual_third (hd : Data Q m r b) (hb : 0 < b) (δ : ℝ) :
    avg Q (fun x => residual Q r δ x^3) = 1 + 3*(z Q r/δ^2) + w Q r/δ^3 := by
  have he : (fun x => residual Q r δ x^3) =
      (fun x => 1 + (3/δ)*(R Q r x-1) +
        (3/δ^2)*(R Q r x-1)^2 + (1/δ^3)*(R Q r x-1)^3) := by
    funext x
    unfold residual
    ring
  rw [he, cubic hd hb]
  ring

theorem residual_estimates (hh : 2 ≤ h) (hd : Data Q m r b) (hb : 0 < b)
    (hl : ∀ x ∈ Q, 1-δ ≤ R Q r x) (hp : 0 < δ) :
    z Q r ≤ δ^2 ∧ 1 + 3*(z Q r/δ^2) + w Q r/δ^3 ≤ 6 := by
  have hm := residual_measurable hd δ
  have hn := residual_nonneg hl hp
  have hc := residual_concave hd hb hp
  have ha := residual_mean hd hb δ
  have hv := berwald_avg_sub_one_sq_le hh hd.body hm hn hc ha
  rw [residual_variance] at hv
  refine ⟨(div_le_one (by positivity)).mp (hv.trans ?_), ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [← residual_third hd hb]
    exact berwald_avg_cube_le hh hd.body hm hn hc ha

/-- Comparison of normalized covariance determinants for an isotropic band. -/
theorem strict_of_product (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hcov : cov (band Q m r) = 1) (hp : 1 < u Q r * (cov Q).det) :
    iso (band Q m r) < iso Q := by
  have hv := hd.body.vol_pos
  have hr := avg_r_pos hb hd
  rw [iso, iso, volume_eq hd hb hK, hcov, Matrix.det_one, mul_one, pow_succ]
  unfold u at hp
  field_simp
  linarith only [hp]

end Chord.Stats
end Segments
