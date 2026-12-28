-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Gamma
public import Segments.PrismWhiten

@[expose] public section
noncomputable section
namespace Segments

set_option autoImplicit false
open MeasureTheory
namespace Chord.Reverse

/-! The reverse quadratic test of §2 and its planar specialization.

We pull a quadratic test on the whitened body back to Q and pair it with 1 − R.
The moment conditions evaluate this pairing exactly. The same trace calculation
then applies to both sets of variance constants.
-/

variable {h : ℕ} {Q : Set (Vec h)} {R : Vec h → ℝ}

private theorem avg_add {f g : Vec h → ℝ} (hf : IntegrableOn f Q) (hg : IntegrableOn g Q) :
    avg Q (fun x => f x + g x) = avg Q f + avg Q g := by
  unfold avg
  rw [integral_add hf hg, add_div]

private theorem avg_sub {f g : Vec h → ℝ} (hf : IntegrableOn f Q) (hg : IntegrableOn g Q) :
    avg Q (fun x => f x - g x) = avg Q f - avg Q g := by
  unfold avg
  rw [integral_sub hf hg, sub_div]

private theorem avg_const (hQ : Body Q) (a : ℝ) : avg Q (fun _ => a) = a := by
  rw [avg, setIntegral_const, smul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hQ.vol_pos.ne']

private theorem avg_scale (Q : Set (Vec h)) (a : ℝ) (f : Vec h → ℝ) :
    avg Q (fun x => a * f x) = a * avg Q f := by
  rw [avg, integral_const_mul, mul_div_assoc]
  rfl

private theorem avg_sq_nonneg (hQ : Body Q) (f : Vec h → ℝ) :
    0 ≤ avg Q (fun x => f x ^ 2) :=
  div_nonneg (integral_nonneg fun _ => sq_nonneg _) hQ.vol_pos.le

/-- Cauchy–Schwarz for uniform averages, including the zero second moment case. -/
private theorem cauchy (hQ : Body Q) {g f : Vec h → ℝ}
    (hg : IntegrableOn (fun x => g x ^ 2) Q)
    (hgf : IntegrableOn (fun x => g x * f x) Q)
    (hf : IntegrableOn (fun x => f x ^ 2) Q) :
    avg Q (fun x => g x * f x) ^ 2 ≤
      avg Q (fun x => g x ^ 2) * avg Q (fun x => f x ^ 2) := by
  have hn (t : ℝ) : 0 ≤ avg Q (fun x => g x ^ 2) * (t * t) +
      (2 * avg Q (fun x => g x * f x)) * t + avg Q (fun x => f x ^ 2) := by
    have he : (fun x => (t * g x + f x) ^ 2) =
        fun x => (t * t) * g x ^ 2 + (2 * t) * (g x * f x) + f x ^ 2 := by
      funext x
      ring
    have hp := avg_sq_nonneg hQ (fun x => t * g x + f x)
    have hi : IntegrableOn (fun x => (t * t) * g x ^ 2) Q := Integrable.const_mul hg _
    have hj : IntegrableOn (fun x => (2 * t) * (g x * f x)) Q := Integrable.const_mul hgf _
    have hij : IntegrableOn (fun x => (t * t) * g x ^ 2 + (2 * t) * (g x * f x)) Q :=
      hi.add hj
    rw [he, avg_add hij hf, avg_add hi hj, avg_scale, avg_scale] at hp
    linarith only [hp]
  have hd := discrim_le_zero hn
  unfold discrim at hd
  linarith only [hd]

private theorem weighted_integrable (hQ : Body Q) (hr : Measurable R)
    (hbd : ∃ C : ℝ, ∀ x ∈ Q, |R x| ≤ C)
    {f : Vec h → ℝ} (hf : Continuous f) : IntegrableOn (fun x => R x * f x) Q := by
  obtain ⟨C, hC⟩ := hbd
  refine Integrable.bdd_mul (c := C) (hf.continuousOn.integrableOn_compact hQ.compact)
    hr.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hQ.compact.measurableSet] with x hx
  exact (Real.norm_eq_abs _).trans_le (hC x hx)

private theorem centered_cauchy (hQ : Body Q) (hr : Measurable R)
    (hbd : ∃ C : ℝ, ∀ x ∈ Q, |R x| ≤ C) (hmean : avg Q R = 1)
    {f : Vec h → ℝ} (hf : Continuous f) :
    (avg Q f - avg Q (fun x => R x * f x)) ^ 2 ≤
      avg Q (fun x => (R x - 1) ^ 2) * variance Q f := by
  let a := avg Q f
  have hi : IntegrableOn f Q := hf.continuousOn.integrableOn_compact hQ.compact
  have hr' : IntegrableOn R Q := by
    simpa using weighted_integrable hQ hr hbd (continuous_const (y := (1 : ℝ)))
  have hone : IntegrableOn (fun _ : Vec h => (1 : ℝ)) Q :=
    integrableOn_const hQ.compact.measure_lt_top.ne
  have hg : IntegrableOn (fun x => R x - 1) Q := hr'.sub hone
  have hgg : IntegrableOn (fun x => (R x - 1) ^ 2) Q := by
    obtain ⟨C, hC⟩ := hbd
    refine IntegrableOn.of_bound hQ.compact.measure_lt_top
      (((hr.sub measurable_const).pow_const 2).aestronglyMeasurable) ((C + 1) ^ 2) ?_
    filter_upwards [ae_restrict_mem hQ.compact.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (add_le_add (hC x hx) (abs_one.le))) _
  have hf' : Continuous (fun x => f x - a) := hf.sub continuous_const
  have hgf := hg.mul_continuousOn hf'.continuousOn hQ.compact
  have hpair : avg Q (fun x => (R x - 1) * (f x - a)) =
      avg Q (fun x => R x * f x) - avg Q f := by
    have he : (fun x => (R x - 1) * (f x - a)) =
        fun x => (R x * f x - f x) - a * (R x - 1) := by
      funext x
      ring
    have hj : IntegrableOn (fun x => a * (R x - 1)) Q := Integrable.const_mul hg _
    have hk : IntegrableOn (fun x => R x * f x - f x) Q :=
      (weighted_integrable hQ hr hbd hf).sub hi
    rw [he, avg_sub hk hj,
      avg_sub (weighted_integrable hQ hr hbd hf) hi, avg_scale,
      avg_sub hr' hone, hmean, avg_const hQ]
    ring
  have hvar : avg Q (fun x => (f x - a) ^ 2) = variance Q f := by
    have he : (fun x => (f x - a) ^ 2) =
        fun x => (f x ^ 2 - (2 * a) * f x) + a ^ 2 := by
      funext x
      ring
    have hf₂ : IntegrableOn (fun x => f x ^ 2) Q :=
      (hf.pow 2).continuousOn.integrableOn_compact hQ.compact
    have hj : IntegrableOn (fun x => (2 * a) * f x) Q := Integrable.const_mul hi _
    have hk : IntegrableOn (fun _ : Vec h => a ^ 2) Q :=
      integrableOn_const hQ.compact.measure_lt_top.ne
    have hij : IntegrableOn (fun x => f x ^ 2 - (2 * a) * f x) Q := hf₂.sub hj
    rw [he, avg_add hij hk, avg_sub hf₂ hj, avg_scale, avg_const hQ, variance]
    dsimp [a]
    ring
  rw [sub_sq_comm, ← hpair, ← hvar]
  exact cauchy hQ hgg hgf ((hf'.pow 2).continuousOn.integrableOn_compact hQ.compact)

private theorem avg_weighted_sum (hQ : Body Q) (hr : Measurable R)
    (hbd : ∃ C : ℝ, ∀ x ∈ Q, |R x| ≤ C)
    (f : Fin h → Vec h → ℝ) (hf : ∀ i, Continuous (f i)) :
    avg Q (fun x => R x * ∑ i, f i x) = ∑ i, avg Q (fun x => R x * f i x) := by
  simp only [Finset.mul_sum, avg]
  rw [integral_finsetSum _ (fun i _ => weighted_integrable hQ hr hbd (hf i)), Finset.sum_div]

private theorem quad_expand (N : Mat h) (x : Vec h) :
    quad N x = ∑ i, ∑ j, N i j * (x i * x j) := by
  simp only [quad, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm (x _)]

private theorem quad_continuous (N : Mat h) : Continuous (quad N) := by
  rw [funext (quad_expand N)]
  fun_prop

/-- Identity weighted second moments determine every weighted quadratic average. -/
private theorem weighted_quad (hQ : Body Q) (hr : Measurable R)
    (hbd : ∃ C : ℝ, ∀ x ∈ Q, |R x| ≤ C)
    (hmom : ∀ i j : Fin h, avg Q (fun x => R x * (x i * x j)) =
      if i = j then (1 : ℝ) else 0) (B : Mat h) :
    avg Q (fun x => R x * quad B x) = B.trace := by
  have entry (i j : Fin h) :
      avg Q (fun x => R x * (B i j * (x i * x j))) =
        B i j * (if i = j then (1 : ℝ) else 0) := by
    simp_rw [mul_left_comm (R _) (B i j)]
    rw [avg_scale, hmom]
  rw [funext (quad_expand B), avg_weighted_sum hQ hr hbd
    (fun i x => ∑ j, B i j * (x i * x j)) (by intros; fun_prop)]
  change _ = ∑ i, B i i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [avg_weighted_sum hQ hr hbd (fun j x => B i j * (x i * x j)) (by intros; fun_prop)]
  simp [entry]

private theorem quad_pullback (A N : Mat h) (x : Vec h) :
    quad N (A.mulVec x) = quad (A.transpose * (N * A)) x := by
  rw [quad, quad, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x,
    Matrix.vecMul_transpose, Matrix.mulVec_mulVec]

/-- Pull the test back to Q. Its weighted and unweighted averages are computed
using the original moment constraints and isotropy of the image, respectively. -/
private theorem quadratic_test (hQ : Body Q) (hr : Measurable R)
    (hbd : ∃ C : ℝ, ∀ x ∈ Q, |R x| ≤ C) (hmean : avg Q R = 1)
    (hmom : ∀ i j : Fin h, avg Q (fun x => R x * (x i * x j)) =
      if i = j then (1 : ℝ) else 0)
    (W : Vec h ≃ₗ[ℝ] Vec h) (hw : cov (W '' Q) = 1) (N : Mat h) :
    let A := LinearMap.toMatrix' W.toLinearMap
    (N * (1 - A * A.transpose)).trace ^ 2 ≤
      avg Q (fun x => (R x - 1) ^ 2) * variance (W '' Q) (quad N) := by
  let A := LinearMap.toMatrix' W.toLinearMap
  have hA (x : Vec h) : W x = A.mulVec x := by
    dsimp [A]
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have htest := centered_cauchy hQ hr hbd hmean (f := fun x => quad N (W x))
    ((quad_continuous N).comp W.continuous_of_finiteDimensional)
  have hf : avg Q (fun x => quad N (W x)) = N.trace := by
    rw [← avg_image W Q (quad N)]
    exact GammaDilation.mean (hQ.linear_image W) hw N
  have hrf : avg Q (fun x => R x * quad N (W x)) = (N * (A * A.transpose)).trace := by
    simp_rw [hA, quad_pullback]
    rw [weighted_quad hQ hr hbd hmom, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hv : variance Q (fun x => quad N (W x)) = variance (W '' Q) (quad N) := by
    rw [variance, variance, avg_image, avg_image]
  rw [hf, hrf, hv] at htest
  dsimp only
  rw [mul_sub, mul_one, Matrix.trace_sub]
  exact htest

/-- For N = D + cI, the relation on e gives m tr N = k c. Thus the variance
bound on N reduces to k tr(ND). The last step avoids division by tr(ND). -/
private theorem trace_test {k m e z : ℝ} (hk : 0 ≤ k) (hz : 0 ≤ z)
    (he : e * (k - h * m) = m) {D : Mat h} (hD : D.IsSymm)
    (ht : ∀ N : Mat h, N.IsSymm →
      (N * D).trace ^ 2 ≤ z * (k * (N * N).trace - m * N.trace ^ 2)) :
    (D * D).trace + e * D.trace ^ 2 ≤ k * z := by
  let c := e * D.trace
  let N := D + c • (1 : Mat h)
  have hN : N.IsSymm := hD.add (Matrix.isSymm_one.smul _)
  have htr : N.trace = D.trace + c * h := by
    simp [N, Matrix.trace_add, Matrix.trace_smul]
  have hc : m * N.trace = k * c := by
    rw [htr]
    dsimp [c]
    linear_combination -D.trace * he
  have hNN : N * N = N * D + c • N := by
    change N * (D + c • (1 : Mat h)) = _
    rw [mul_add, Matrix.mul_smul, mul_one]
  have hv : k * (N * N).trace - m * N.trace ^ 2 = k * (N * D).trace := by
    rw [hNN, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    linear_combination -N.trace * hc
  have hF : (N * D).trace = (D * D).trace + e * D.trace ^ 2 := by
    rw [show N = D + c • (1 : Mat h) from rfl, add_mul, Matrix.smul_mul, one_mul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    dsimp [c]
    ring
  rw [← hF]
  have hs := ht N hN
  rw [hv] at hs
  by_contra! hlt
  have hp := (mul_nonneg hk hz).trans_lt hlt
  nlinarith only [hs, mul_lt_mul_of_pos_right hlt hp]

/-- For any whitening matrix A, the two traces of I − A Aᵀ coincide with
those of I − C⁻¹. This avoids a symmetry assumption on the chosen whitening. -/
private theorem whitening_traces {A C : Mat h} (hw : A * C * A.transpose = 1) :
    let D := 1 - A * A.transpose
    let J := 1 - C⁻¹
    D.trace = J.trace ∧ (D * D).trace = (J * J).trace := by
  have hinv : C⁻¹ = A.transpose * A := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.mul_assoc]
    exact mul_eq_one_comm.mp hw
  have hsq : (A * A.transpose * (A * A.transpose)).trace =
      (A.transpose * A * (A.transpose * A)).trace := by
    simpa only [sq] using Matrix.trace_mul_pow_comm A A.transpose 2
  dsimp only
  rw [hinv]
  simp only [mul_sub, sub_mul, one_mul, mul_one, Matrix.trace_sub, hsq,
    Matrix.trace_mul_comm A A.transpose, and_self]

private theorem of_variance (hQ : Body Q) {k m e : ℝ} (hk : 0 ≤ k)
    (he : e * (k - h * m) = m)
    (hvar : ∀ P : Set (Vec h), Body P → cov P = 1 → ∀ N : Mat h, N.IsSymm →
      variance P (quad N) ≤ k * (N * N).trace - m * N.trace ^ 2)
    (hr : Measurable R) (hbd : ∃ C : ℝ, ∀ x ∈ Q, |R x| ≤ C) (hmean : avg Q R = 1)
    (hmom : ∀ i j : Fin h, avg Q (fun x => R x * (x i * x j)) =
      if i = j then (1 : ℝ) else 0) :
    let J := (1 : Mat h) - (cov Q)⁻¹
    (J * J).trace + e * J.trace ^ 2 ≤ k * avg Q (fun x => (R x - 1) ^ 2) := by
  obtain ⟨W, hw⟩ := hQ.exists_whitening
  have hcov := hw
  rw [Zono.cov_linear W hQ.compact] at hcov
  obtain ⟨htr, hsq⟩ := whitening_traces hcov
  have hz := avg_sq_nonneg hQ (fun x => R x - 1)
  dsimp only
  rw [← htr, ← hsq]
  refine trace_test hk hz he (Matrix.isSymm_one.sub (Matrix.isSymm_mul_transpose_self _)) ?_
  intro N hN
  exact (quadratic_test hQ hr hbd hmean hmom W hw N).trans
    (mul_le_mul_of_nonneg_left (hvar _ (hQ.linear_image W) hw N hN) hz)

/-- Section 2, first inequality of (reverse), with the uniform variance bound
obtained from the published log-concave variance theorem. -/
theorem trace_bound {h : ℕ} (hh : 2 ≤ h) {Q : Set (Vec h)} (hQ : Body Q)
    (hp : Published.VarianceBound) {R : Vec h → ℝ} (hr : Measurable R)
    (hbd : ∃ C : ℝ, ∀ x ∈ Q, |R x| ≤ C) (hmean : avg Q R = 1)
    (hmom : ∀ i j : Fin h, avg Q (fun x => R x * (x i * x j)) =
      if i = j then (1 : ℝ) else 0) :
    let J := (1 : Mat h) - (cov Q)⁻¹
    (J * J).trace + High.η h * J.trace ^ 2 ≤ High.K h * avg Q (fun x => (R x - 1) ^ 2) := by
  have hn : 0 ≤ (h : ℝ) := Nat.cast_nonneg h
  exact of_variance hQ (High.K_pos hn).le (m := High.μ h) (e := High.η h)
    (div_mul_cancel₀ _ (High.K_sub_bounds hn).1.ne')
    (fun _ hP hi => uniform_variance hp (by omega) hP hi) hr hbd hmean hmom

/-- Planar version used for the three-dimensional body. The planar variance
constants 2 and 3/5 yield the trace correction 3/4. -/
theorem planar_trace_bound {Q : Set (Vec 2)} (hQ : Body Q) (hp : PlanarVariance)
    {R : Vec 2 → ℝ} (hr : Measurable R) (hbd : ∃ C : ℝ, ∀ x ∈ Q, |R x| ≤ C)
    (hmean : avg Q R = 1)
    (hmom : ∀ i j : Fin 2, avg Q (fun x => R x * (x i * x j)) =
      if i = j then (1 : ℝ) else 0) :
    let J := (1 : Mat 2) - (cov Q)⁻¹
    (J * J).trace + 3 / 4 * J.trace ^ 2 ≤ 2 * avg Q (fun x => (R x - 1) ^ 2) := by
  exact of_variance hQ (k := 2) (m := 3 / 5) (e := 3 / 4) (by norm_num) (by norm_num)
    (fun P hP hi N hN => (hp P hP hi N hN).1) hr hbd hmean hmom

end Chord.Reverse
end Segments
