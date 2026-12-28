-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.ForwardWeighted
public import Segments.ForwardMatrix

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false

namespace Chord.Forward

variable {h : ℕ} {Q : Set (Vec h)} {m r : Vec h → ℝ} {b : ℝ}

/-! Moments of a block diagonal quadratic form on the vertical fibers.
All constants below are for the uniform law on a single interval. -/

/-- Variance of the square of a uniform point on [c-u,c+u]. -/
def loss (c u : ℝ) : ℝ := 4 * u ^ 4 / 45 + 4 * c ^ 2 * u ^ 2 / 3

/-- Conditional mean of the centered quadratic form. -/
def center (N : Mat h) (a : ℝ) (m r : Vec h → ℝ) (x : Vec h) : ℝ :=
  quad N x + a * (m x ^ 2 + r x ^ 2 / 3) - (N.trace + a)

private theorem fiber_pow (c u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
    (∫ y in Icc (c-u) (c+u), y ^ k) =
      ((c+u) ^ (k+1) - (c-u) ^ (k+1)) / ((k : ℝ) + 1) := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : c-u ≤ c+u), integral_pow]

theorem fiber_first (c u d a T : ℝ) (hu : 0 ≤ u) :
    (∫ y in Icc (c-u) (c+u), d + a * y ^ 2 - T) =
      2 * u * (d + a * (c ^ 2 + u ^ 2 / 3) - T) := by
  have hi (f : ℝ → ℝ) (hf : Continuous f) : IntegrableOn f (Icc (c-u) (c+u)) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_sub (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)), integral_const_mul, fiber_pow c u hu,
    setIntegral_const, setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]
  norm_num
  ring

theorem fiber_second (c u d a T : ℝ) (hu : 0 ≤ u) :
    (∫ y in Icc (c-u) (c+u), (d + a * y ^ 2 - T) ^ 2) =
      2 * u * ((d + a * (c ^ 2 + u ^ 2 / 3) - T) ^ 2 + a ^ 2 * loss c u) := by
  have hi (f : ℝ → ℝ) (hf : Continuous f) : IntegrableOn f (Icc (c-u) (c+u)) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  have expand (y : ℝ) : (d + a * y ^ 2 - T) ^ 2 =
      (d - T) ^ 2 + (2 * (d - T) * a) * y ^ 2 + a ^ 2 * y ^ 4 := by ring
  simp_rw [expand]
  rw [integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)), integral_const_mul,
    integral_const_mul, fiber_pow c u hu, fiber_pow c u hu, setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith)]
  norm_num [loss]
  ring

/-- Convert an unnormalized integral on each vertical interval into an
average on the base, with the relative chord length as density. -/
theorem avg_band (hb : 0 < b) (hD : Data Q m r b) (hK : Body (band Q m r))
    (f : Vec (h+1) → ℝ) (hf : Continuous f) (g : Vec h → ℝ)
    (hfg : ∀ x ∈ Q, (∫ y in Icc (m x - r x) (m x + r x), f (Fin.cons y x)) =
      2 * r x * g x) :
    avg (band Q m r) f = avg Q (fun x => r x / avg Q r * g x) := by
  have hQ := hD.body.compact.measurableSet
  have hS := hK.compact.measurableSet
  have hvol : volume.real (band Q m r) = 2 * avg Q r * volume.real Q := by
    rw [volume_band hQ hS hK.compact.measure_lt_top (fun x hx => hb.le.trans (hD.width x hx)),
      integral_const_mul, avg, mul_assoc, div_mul_cancel₀ _ hD.body.vol_pos.ne']
  have e : (∫ z in band Q m r, f z) = 2 * ∫ x in Q, r x * g x := by
    rw [integral_band hQ hS (hf.continuousOn.integrableOn_compact hK.compact),
      ← integral_const_mul]
    apply setIntegral_congr_fun hQ
    intro x hx
    exact (hfg x hx).trans (mul_assoc _ _ _)
  have hp := avg_r_pos hb hD
  have hv := hD.body.vol_pos
  rw [avg, avg, e, hvol]
  simp_rw [div_mul_eq_mul_div, integral_div]
  field_simp

theorem variance_centered (hQ : Body Q) (f : Vec h → ℝ) (hf : Continuous f) :
    variance Q f = avg Q (fun x => (f x - avg Q f) ^ 2) := by
  have hi (g : Vec h → ℝ) (hg : Continuous g) : IntegrableOn g Q :=
    hg.continuousOn.integrableOn_compact hQ.compact
  have e (x : Vec h) : (f x - avg Q f) ^ 2 =
      f x ^ 2 - (2 * avg Q f) * f x + avg Q f ^ 2 := by ring
  simp_rw [e]
  rw [avg_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    avg_sub (hi _ (by fun_prop)) (hi _ (by fun_prop)), avg_mul, avg_const hQ, variance]
  ring

theorem int_center (hD : Data Q m r b) (N : Mat h) (a : ℝ) :
    IntegrableOn (center N a m r) Q := by
  have hc := quad_cont N
  exact int_data hD (fun x c u => quad N x + a * (c ^ 2 + u ^ 2 / 3) - (N.trace + a))
    (by fun_prop)

theorem int_weighted_center (hD : Data Q m r b) (N : Mat h) (a : ℝ) (k : ℕ) :
    IntegrableOn (fun x => r x / avg Q r * center N a m r x ^ k) Q := by
  have hc := quad_cont N
  exact int_data hD (fun x c u => u / avg Q r *
    (quad N x + a * (c ^ 2 + u ^ 2 / 3) - (N.trace + a)) ^ k) (by fun_prop)

theorem int_loss (hD : Data Q m r b) :
    IntegrableOn (fun x => r x / avg Q r * loss (m x) (r x)) Q :=
  int_data hD (fun _ c u => u / avg Q r * loss c u) (by unfold loss; fun_prop)

theorem weighted_mean_zero (hb : 0 < b) (hD : Data Q m r b) (hK : Body (band Q m r))
    (hcov : cov (band Q m r) = 1) (N : Mat h) (a : ℝ) :
    avg Q (fun x => r x / avg Q r * center N a m r x) = 0 := by
  have hc := quad_cont (block N a)
  have e := avg_band hb hD hK (fun z => quad (block N a) z - (N.trace + a))
    (hc.sub continuous_const) (center N a m r) (by
      intro x hx
      simp_rw [block_quad]
      exact fiber_first _ _ _ _ _ (hb.le.trans (hD.width x hx)))
  rw [← e, avg_sub (hc.continuousOn.integrableOn_compact hK.compact)
    (integrableOn_const hK.compact.measure_lt_top.ne), GammaDilation.mean hK hcov,
    block_trace, avg_const hK, sub_self]

/-- Total variance equals the variance of the conditional mean plus the
mean of the conditional variance. -/
theorem variance_decomposition (hb : 0 < b) (hD : Data Q m r b) (hK : Body (band Q m r))
    (hcov : cov (band Q m r) = 1) (N : Mat h) (a : ℝ) :
    variance (band Q m r) (quad (block N a)) =
      avg Q (fun x => r x / avg Q r * center N a m r x ^ 2) +
        a ^ 2 * avg Q (fun x => r x / avg Q r * loss (m x) (r x)) := by
  have hc := quad_cont (block N a)
  rw [variance_centered hK _ hc, GammaDilation.mean hK hcov, block_trace]
  have e := avg_band hb hD hK (fun z => (quad (block N a) z - (N.trace + a)) ^ 2)
    ((hc.sub continuous_const).pow 2)
    (fun x => center N a m r x ^ 2 + a ^ 2 * loss (m x) (r x)) (by
      intro x hx
      simp_rw [block_quad]
      exact fiber_second _ _ _ _ _ (hb.le.trans (hD.width x hx)))
  have hi : IntegrableOn (fun x => a ^ 2 * (r x / avg Q r * loss (m x) (r x))) Q :=
    (int_loss hD).integrable.const_mul _
  rw [e, ← avg_mul, ← avg_add (int_weighted_center hD N a 2) hi]
  apply congrArg (avg Q)
  funext x
  ring

/-- Pairing of the centered conditional mean with the uniform base. -/
theorem avg_center (hD : Data Q m r b) (N : Mat h) (a : ℝ) :
    avg Q (center N a m r) =
      (N * (cov Q - 1)).trace +
        a * (avg Q (fun x => m x ^ 2) - (1 - avg Q (fun x => r x ^ 2) / 3)) := by
  have hc := quad_cont N
  have im : IntegrableOn (fun x => m x ^ 2) Q :=
    int_data hD (fun _ c _ => c ^ 2) (by fun_prop)
  have ir : IntegrableOn (fun x => r x ^ 2 / 3) Q :=
    int_data hD (fun _ _ u => u ^ 2 / 3) (by fun_prop)
  have ia : IntegrableOn (fun x => a * (m x ^ 2 + r x ^ 2 / 3)) Q :=
    (im.add ir).integrable.const_mul _
  have iq : IntegrableOn (quad N) Q := hc.continuousOn.integrableOn_compact hD.body.compact
  have ih : IntegrableOn (fun x => quad N x + a * (m x ^ 2 + r x ^ 2 / 3)) Q := iq.add ia
  have ed : avg Q (fun x => r x ^ 2 / 3) = avg Q (fun x => r x ^ 2) / 3 := by
    rw [avg, avg, integral_div]
    ring
  unfold center
  rw [avg_sub ih (integrableOn_const hD.body.compact.measure_lt_top.ne),
    avg_const hD.body, avg_add iq ia, avg_quad hD.body, avg_mul, avg_add im ir, ed,
    mul_sub N, mul_one, Matrix.trace_sub]
  ring

end Chord.Forward
end Segments
