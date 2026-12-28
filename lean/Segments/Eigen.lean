-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.EigenFourth
public import Segments.Spectral
public import Segments.PrismCovariance

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false

open Set MeasureTheory
namespace Eigen

/-! ## The eigenvalue estimate of Section 6

For a unit eigenvector v of covariance with eigenvalue d, use the test
f(x) = (v · x)² / d. Its uniform mean is one and its R-weighted mean
is 1/d. The fourth moment estimate bounds the variance of this test. -/

variable {h : ℕ} {Q : Set (Vec h)} {R f : Vec h → ℝ}

/-- Expand a weighted linear coordinate inside a uniform average. -/
private theorem avg_dot_mul (hQ : Body Q) (hi : IntegrableOn R Q)
    (v : Vec h) (hf : Continuous f) :
    avg Q (fun x => R x * (dotProduct v x * f x)) =
      ∑ i, v i * avg Q (fun x => R x * (x i * f x)) := by
  have hint (i : Fin h) : IntegrableOn (fun x => v i * (R x * (x i * f x))) Q :=
    Integrable.const_mul (hi.mul_continuousOn ((continuous_apply i).mul hf).continuousOn
      hQ.compact) _
  have he (x : Vec h) : R x * (dotProduct v x * f x) =
      ∑ i, v i * (R x * (x i * f x)) := by
    rw [dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [he, avg]
  rw [integral_finsetSum _ (fun i _ => hint i), Finset.sum_div]
  simp only [integral_const_mul, mul_div_assoc]

private theorem weighted_second_moment (hQ : Body Q) (hi : IntegrableOn R Q)
    (hmom : ∀ i j : Fin h, avg Q (fun x => R x * (x i * x j)) =
      if i = j then (1 : ℝ) else 0) (v : Vec h) :
    avg Q (fun x => R x * dotProduct v x ^ 2) = normSq v := by
  have hc : Continuous (fun x : Vec h => dotProduct v x) :=
    continuous_const.dotProduct continuous_id
  simp only [sq]
  rw [avg_dot_mul hQ hi v hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun x => R x * (x i * dotProduct v x)) =
    (fun x => R x * (dotProduct v x * x i)) by funext x; rw [mul_comm (x i)],
    avg_dot_mul hQ hi v (continuous_apply i)]
  simp [hmom]

private theorem centered_pair (hQ : Body Q) (hi : IntegrableOn R Q)
    (hmean : avg Q R = 1) (hf : Continuous f) (hfm : avg Q f = 1) :
    avg Q (fun x => (R x - 1) * (f x - 1)) = avg Q (fun x => R x * f x) - 1 := by
  have hif := hf.continuousOn.integrableOn_compact hQ.compact (μ := volume)
  have hiR := hi.mul_continuousOn hf.continuousOn hQ.compact
  have hi1 : IntegrableOn (fun _ : Vec h => (1 : ℝ)) Q :=
    integrableOn_const hQ.compact.measure_lt_top.ne
  have he : (fun x => (R x - 1) * (f x - 1)) =
      fun x => (R x * f x - R x) - (f x - 1) := by funext x; ring
  have ha : IntegrableOn (fun x => R x * f x - R x) Q := hiR.sub hi
  have hb : IntegrableOn (fun x => f x - 1) Q := hif.sub hi1
  unfold avg at hmean hfm ⊢
  rw [he, integral_sub ha hb, integral_sub hiR hi,
    integral_sub hif hi1, setIntegral_const, smul_eq_mul, mul_one,
    sub_div, sub_div, sub_div, hmean, hfm, div_self hQ.vol_pos.ne']
  ring

private theorem avg_cauchy (hQ : Body Q) (hr : Measurable R)
    (hbd : ∃ C : ℝ, ∀ x ∈ Q, |R x| ≤ C) (hf : Continuous f) :
    |avg Q (fun x => (R x - 1) * (f x - 1))| ≤
      Real.sqrt (avg Q (fun x => (R x - 1) ^ 2)) *
        Real.sqrt (avg Q (fun x => (f x - 1) ^ 2)) := by
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hQ.compact.measure_lt_top.ne
  have hLp (g : Vec h → ℝ) (hg : Measurable g)
      (hb : ∃ C : ℝ, ∀ x ∈ Q, |g x| ≤ C) :
      MemLp (fun x => g x - 1) (ENNReal.ofReal 2) (volume.restrict Q) := by
    obtain ⟨C, hC⟩ := hb
    refine MemLp.of_bound (hg.sub measurable_const).aestronglyMeasurable (C + 1) ?_
    filter_upwards [ae_restrict_mem hQ.compact.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (hC x hx) abs_one.le)
  have hfb : ∃ C : ℝ, ∀ x ∈ Q, |f x| ≤ C := by
    simpa only [Real.norm_eq_abs] using hQ.compact.exists_bound_of_continuousOn hf.continuousOn
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (hLp R hr hbd) (hLp f hf.measurable hfb)
  simp only [Real.norm_eq_abs, ← abs_mul, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hcs
  have hn (g : Vec h → ℝ) : 0 ≤ ∫ x in Q, (g x - 1) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  rw [avg, avg, avg, abs_div, abs_of_pos hQ.vol_pos, Real.sqrt_div (hn R),
    Real.sqrt_div (hn f), div_mul_div_comm, Real.mul_self_sqrt hQ.vol_pos.le]
  exact div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans hcs) hQ.vol_pos.le

private theorem avg_scale (Q : Set (Vec h)) (c : ℝ) (g : Vec h → ℝ) :
    avg Q (fun x => c * g x) = c * avg Q g := by
  rw [avg, avg, integral_const_mul, mul_div_assoc]

/-- A normalized square of a coordinate has variance bounded by the
fourth-moment constant minus one. -/
private theorem normalized_variance (hh : 0 < h) (hQ : Body Q)
    (v : Vec h) {d : ℝ} (hd : 0 < d)
    (hdv : avg Q (fun x => dotProduct v x ^ 2) = d) :
    avg Q (fun x => (d⁻¹ * dotProduct v x ^ 2 - 1) ^ 2) ≤
      6 * ((h : ℝ) + 1) * (h + 2) / ((h + 3) * (h + 4)) - 1 := by
  let g := fun x => d⁻¹ * dotProduct v x ^ 2
  have hc : Continuous g :=
    continuous_const.mul ((continuous_const.dotProduct continuous_id).pow 2)
  have hm : avg Q g = 1 := by
    rw [show g = fun x => d⁻¹ * dotProduct v x ^ 2 from rfl,
      avg_scale, hdv, inv_mul_cancel₀ hd.ne']
  have hi : IntegrableOn g Q := hc.continuousOn.integrableOn_compact hQ.compact
  change avg Q (fun x => (g x - 1) ^ 2) ≤ _
  simp only [sq (g _ - 1)]
  rw [centered_pair hQ hi hm hc hm]
  refine sub_le_sub ?_ le_rfl
  have he : (fun x => g x * g x) = fun x => (d⁻¹) ^ 2 * dotProduct v x ^ 4 := by
    funext x
    dsimp only [g]
    ring
  rw [he, avg_scale]
  have hfour := direction_fourth_moment hh hQ v
  rw [hdv] at hfour
  exact (mul_le_mul_of_nonneg_left hfour (sq_nonneg d⁻¹)).trans_eq (by field_simp)

/-- Equation (fourth) for each eigenvalue of J = 1 − (cov Q)⁻¹.
Only the normalization and weighted second moments of R are required
in addition to measurability and boundedness. -/
theorem q_bound (hh : 2 ≤ h) (hQ : Body Q) (hr : Measurable R)
    (hbd : ∃ C : ℝ, ∀ x ∈ Q, |R x| ≤ C) (hmean : avg Q R = 1)
    (hmom : ∀ i j : Fin h, avg Q (fun x => R x * (x i * x j)) =
      if i = j then (1 : ℝ) else 0) (i : Fin h) :
    |Spectral.q hQ.cov_posDef i| ≤ Real.sqrt (avg Q (fun x => (R x - 1) ^ 2)) *
      Real.sqrt (6 * ((h : ℝ) + 1) * (h + 2) / ((h + 3) * (h + 4)) - 1) := by
  have hi : IntegrableOn R Q := by
    obtain ⟨C, hC⟩ := hbd
    refine IntegrableOn.of_bound hQ.compact.measure_lt_top hr.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem hQ.compact.measurableSet] with x hx
    exact (Real.norm_eq_abs _).trans_le (hC x hx)
  let hC := hQ.cov_posDef
  let d := hC.isHermitian.eigenvalues i
  let v := Spectral.eigenvector hC i
  have hd : 0 < d := hC.eigenvalues_pos i
  have hv : dotProduct v v = 1 := Spectral.normSq_eigenvector hC i
  have hvec : (cov Q).mulVec v = d • v :=
    (congrArg (fun A : Mat h => A.mulVec v) (Spectral.diagonalize_C hC)).trans
      (Spectral.fromDiagonal_mulVec hC _ i)
  have hdv : avg Q (fun x => dotProduct v x ^ 2) = d := by
    rw [← quad_cov_eq_avg_sq hQ.compact, quad, hvec, dotProduct_smul,
      smul_eq_mul, hv, mul_one]
  let g := fun x => d⁻¹ * dotProduct v x ^ 2
  have hc : Continuous g :=
    continuous_const.mul ((continuous_const.dotProduct continuous_id).pow 2)
  have hm : avg Q g = 1 := by
    dsimp only [g]
    rw [avg_scale, hdv, inv_mul_cancel₀ hd.ne']
  have hw : avg Q (fun x => R x * g x) = d⁻¹ := by
    dsimp only [g]
    simp_rw [mul_left_comm (R _) d⁻¹]
    rw [avg_scale, weighted_second_moment hQ hi hmom, Spectral.normSq_eigenvector, mul_one]
  have hcs := avg_cauchy hQ hr hbd hc
  rw [centered_pair hQ hi hmean hc hm, hw, abs_sub_comm] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (normalized_variance (by omega) hQ v hd hdv)) (Real.sqrt_nonneg _))

end Eigen
end Segments
