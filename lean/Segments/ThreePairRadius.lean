-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Radial

@[expose] public section
noncomputable section
namespace Segments
namespace ThreePair

set_option autoImplicit false
open Set MeasureTheory Filter Topology

open Chord Chord.Stats Chord.Forward
variable {Q : Set (Vec 2)} {m r : Vec 2 → ℝ} {b c δ : ℝ}

variable {q : ℝ}

private theorem shifted (hp : 0 < q) {f : Vec 2 → ℝ} (hQ : Body Q) (hf : IntegrableOn f Q)
    (w : Vec 2) :
    Integrable (fun y => Q.indicator f (w + q • y)) ∧
      (∫ y, Q.indicator f (w + q • y)) =
        (q^2)⁻¹ * ∫ y in Q, f y := by
  have hq := hQ.compact.measurableSet
  constructor
  · have hi : Integrable (fun y => Q.indicator f (w + y)) :=
      (measurePreserving_add_left volume w).integrable_comp_of_integrable (hf.integrable_indicator hq)
    exact (integrable_comp_smul_iff volume _ hp.ne').mpr hi
  · have he := Measure.integral_comp_smul_of_nonneg volume (fun y => Q.indicator f (w + y))
      q (hR := hp.le)
    rw [integral_add_left_eq_self, integral_indicator hq, smul_eq_mul] at he
    simpa [Vec] using he

private theorem push_pair (hp : 0 < q) (hq' : q < 1) {f g k : Vec 2 → ℝ} (hQ : Body Q)
    (hf : IntegrableOn f Q) (hg : IntegrableOn g Q) (hk : IntegrableOn k Q)
    (hf' : ∀ x ∈ Q, 0 ≤ f x) (hg' : ∀ x ∈ Q, 0 ≤ g x)
    {x : Vec 2} (hx : x ∈ Q)
    (hle : ∀ y ∈ Q, k y ≤ f ((1-q) • x + q • y) +
      g ((1-q) • (-x) + q • y)) :
    q^2 * avg Q k ≤ avg Q f + avg Q g := by
  have hq := hQ.compact.measurableSet
  obtain ⟨hf₁,hf₂⟩ := shifted hp hQ hf ((1-q) • x)
  obtain ⟨hg₁,hg₂⟩ := shifted hp hQ hg ((1-q) • (-x))
  have hb := integral_mono (hk.integrable_indicator hq) (hf₁.add hg₁) (by
    intro y
    simp only [Pi.add_apply]
    by_cases hy : y ∈ Q
    · have hm (z : Vec 2) (hz : z ∈ Q) : (1-q) • z + q • y ∈ Q :=
        hQ.convex hz hy (sub_nonneg.mpr hq'.le) hp.le (sub_add_cancel 1 q)
      rw [indicator_of_mem hy, indicator_of_mem (hm x hx),
        indicator_of_mem (hm (-x) ((hQ.symm _).mp hx))]
      exact hle y hy
    · rw [indicator_of_notMem hy]
      exact add_nonneg (indicator_nonneg hf' _) (indicator_nonneg hg' _))
  simp only [Pi.add_apply] at hb
  rw [integral_indicator hq, integral_add hf₁ hg₁, hf₂, hg₂] at hb
  unfold avg
  rw [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hQ.vol_pos.le
  rw [← mul_add, inv_mul_eq_div] at hb
  exact (le_div_iff₀' (by positivity)).mp hb

private theorem max_one (q X Y : ℝ) :
    q * |Y| + (1-q) * X ≤
      max 0 ((1-q)*X + q*Y) + max 0 ((1-q)*X - q*Y) := by
  rcases le_total 0 Y with h|h
  · rw [abs_of_nonneg h]
    linarith only [le_max_right (0:ℝ) ((1-q)*X + q*Y),
      le_max_left (0:ℝ) ((1-q)*X - q*Y)]
  · rw [abs_of_nonpos h, add_comm (max _ _)]
    linarith only [le_max_right (0:ℝ) ((1-q)*X - q*Y),
      le_max_left (0:ℝ) ((1-q)*X + q*Y)]

private theorem max_two (hp : 0 < q) (hq : q < 1) {X Y : ℝ} (hX : 0 ≤ X) :
    q^2 * Y^2 + 2*((1-q)*X)*q*|Y| ≤
      max 0 ((1-q)*X + q*Y)^2 + max 0 ((1-q)*X - q*Y)^2 := by
  have ht := sub_pos.mpr hq
  rcases le_total 0 Y with h|h
  · rw [abs_of_nonneg h, max_eq_right (by positivity)]
    linarith only [sq_nonneg ((1-q)*X), sq_nonneg (max 0 ((1-q)*X - q*Y))]
  · rw [abs_of_nonpos h, max_eq_right (show 0 ≤ (1-q)*X - q*Y from
      sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hp.le h).trans (mul_nonneg ht.le hX)))]
    linarith only [sq_nonneg ((1-q)*X), sq_nonneg (max 0 ((1-q)*X + q*Y))]

private theorem push_moment (hq : 0 < q) (hq' : q < 1) (hd : Data Q m r b) (hb : 0 < b)
    (l : Vec 2 →ₗ[ℝ] ℝ) {x : Vec 2} (hx : x ∈ Q)
    (j : ℕ) (hj : 0 < j) (k : Vec 2 → ℝ) (hk : IntegrableOn k Q)
    (hle : ∀ y ∈ Q, k y ≤ q * R Q r y *
      (max 0 ((1-q)*l x+q*l y)^j + max 0 ((1-q)*l x-q*l y)^j)) :
    q^2 * avg Q k ≤ avg Q (fun y => R Q r y * |l y|^j) := by
  have hl := l.continuous_of_finiteDimensional
  have hp := avg_r_pos hb hd
  have hr (y : Vec 2) (hy : y ∈ Q) : 0 ≤ R Q r y :=
    div_nonneg (hb.le.trans (hd.width y hy)) hp.le
  have hf : IntegrableOn (fun y => R Q r y * max 0 (l y)^j) Q :=
    int_data hd (fun y _ w => w/avg Q r * max 0 (l y)^j) (by fun_prop)
  have hg : IntegrableOn (fun y => R Q r y * max 0 (-l y)^j) Q :=
    int_data hd (fun y _ w => w/avg Q r * max 0 (-l y)^j) (by fun_prop)
  have hm (y : Vec 2) : |l y|^j = max 0 (l y)^j + max 0 (-l y)^j := by
    rcases le_total 0 (l y) with h|h
    · rw [abs_of_nonneg h, max_eq_right h, max_eq_left (neg_nonpos.mpr h),
        zero_pow hj.ne', add_zero]
    · rw [abs_of_nonpos h, max_eq_left h, max_eq_right (neg_nonneg.mpr h),
        zero_pow hj.ne', zero_add]
  simp_rw [hm, mul_add]
  rw [avg_add hf hg]
  refine push_pair hq hq' hd.body hf hg hk
    (fun y hy => mul_nonneg (hr y hy) (pow_nonneg (le_max_left _ _) _))
    (fun y hy => mul_nonneg (hr y hy) (pow_nonneg (le_max_left _ _) _)) hx ?_
  intro y hy
  have hR (z : Vec 2) (hz : z ∈ Q) :
      q * R Q r y ≤ R Q r ((1-q) • z + q • y) := by
    have hu := (Geometry.radius_concave hd).2 hz hy
      (sub_nonneg.mpr hq'.le) hq.le (sub_add_cancel 1 q)
    simp only [smul_eq_mul] at hu
    unfold R
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((le_add_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr hq'.le) (hb.le.trans (hd.width z hz)))).trans hu) hp.le
  refine (hle y hy).trans ?_
  rw [mul_add]
  simp only [map_add, map_smul, map_neg, smul_eq_mul,
    show -((1-q) * -l x + q * l y) = (1-q)*l x - q*l y by ring]
  exact add_le_add (mul_le_mul_of_nonneg_right (hR _ hx) (pow_nonneg (le_max_left _ _) _))
    (mul_le_mul_of_nonneg_right (hR _ ((hd.body.symm _).mp hx)) (pow_nonneg (le_max_left _ _) _))

private theorem support_limit {X M V : ℝ} (hX : 0 ≤ X)
    (h : ∀ q ∈ Ioo (0:ℝ) 1,
      q^2*(q^2*M + q*((1-q)*X)*1) ≤ M ∧
      q^2*(q^3*V + 2*((1-q)*X)*q^2*M) ≤ V) : X^2 ≤ 10*V := by
  have near (f : ℝ → ℝ) (hf : Continuous f) : Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (f 1)) :=
    hf.continuousAt.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ q in 𝓝[<] (1:ℝ), q ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hu : X ≤ 4*M := by
    have hi : (1:ℝ)^3*X ≤ (1+1+1^2+1^3)*M := by
      refine le_of_tendsto_of_tendsto (b := 𝓝[<] (1:ℝ))
        (f := fun q : ℝ => q^3*X) (g := fun q => (1+q+q^2+q^3)*M)
        (near _ (by fun_prop)) (near _ (by fun_prop)) ?_
      filter_upwards [he] with q hq
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hq.2)
      linarith only [(h q hq).1]
    linarith only [hi]
  have hv : 2*(1:ℝ)^4*X*M ≤ (1+1+1^2+1^3+1^4)*V := by
    refine le_of_tendsto_of_tendsto (b := 𝓝[<] (1:ℝ))
      (f := fun q : ℝ => 2*q^4*X*M) (g := fun q => (1+q+q^2+q^3+q^4)*V)
      (near _ (by fun_prop)) (near _ (by fun_prop)) ?_
    filter_upwards [he] with q hq
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hq.2)
    linarith only [(h q hq).2]
  linarith only [mul_le_mul_of_nonneg_right hu hX, hv]

/-- Push opposite homothetic copies of the base towards ±x. Concavity of
R costs at most one power of the scale in addition to the two from area.
The first two absolute moments in the limit give the support factor 10. -/
theorem radius (hd : Data Q m r b) (hb : 0 < b)
    (l : Vec 2 →ₗ[ℝ] ℝ) {x : Vec 2} (hx : x ∈ Q) :
    (l x)^2 ≤ 10 * avg Q (fun y => R Q r y * (l y)^2) := by
  have hl := l.continuous_of_finiteDimensional
  have hp := avg_r_pos hb hd
  have hr (y : Vec 2) (hy : y ∈ Q) : 0 ≤ R Q r y :=
    div_nonneg (hb.le.trans (hd.width y hy)) hp.le
  have hr' : IntegrableOn (R Q r) Q := int_data hd (fun _ _ w => w/avg Q r) (by fun_prop)
  have hi : IntegrableOn (fun y => R Q r y * |l y|) Q :=
    int_data hd (fun y _ w => w/avg Q r * |l y|) (by fun_prop)
  have hj : IntegrableOn (fun y => R Q r y * (l y)^2) Q :=
    int_data hd (fun y _ w => w/avg Q r * (l y)^2) (by fun_prop)
  have bound (z : Vec 2) (hz : z ∈ Q) (hpos : 0 ≤ l z) :
      (l z)^2 ≤ 10 * avg Q (fun y => R Q r y * (l y)^2) := by
    refine support_limit (M := avg Q (fun y => R Q r y * |l y|)) hpos ?_
    intro q hq
    have hi' := hi.const_mul (q^2)
    have hj' := hr'.const_mul (q * ((1-q) * l z))
    have h1 := push_moment hq.1 hq.2 hd hb l hz 1 (by decide)
      (fun y => q^2 * (R Q r y * |l y|) + q * ((1-q) * l z) * R Q r y)
      (int_data hd (fun y _ w => q^2 * (w/avg Q r * |l y|) +
        q * ((1-q) * l z) * (w/avg Q r)) (by fun_prop)) (by
      intro y hy
      simp only [pow_one]
      refine le_trans ?_
        (mul_le_mul_of_nonneg_left (max_one q (l z) (l y)) (mul_nonneg hq.1.le (hr y hy)))
      exact le_of_eq (by ring))
    simp only [pow_one, avg_add hi' hj', avg_mul, mean hb hd] at h1
    have hk := hj.const_mul (q^3)
    have hw := hi.const_mul (2*((1-q) * l z)*q^2)
    have h2 := push_moment hq.1 hq.2 hd hb l hz 2 (by decide)
      (fun y => q^3 * (R Q r y * l y ^ 2) +
        2*((1-q) * l z)*q^2 * (R Q r y * |l y|))
      (int_data hd (fun y _ w => q^3 * (w/avg Q r * l y^2) +
        2*((1-q) * l z)*q^2 * (w/avg Q r * |l y|)) (by fun_prop)) (by
      intro y hy
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (max_two hq.1 hq.2 (Y := l y) hpos)
        (mul_nonneg hq.1.le (hr y hy)))
      exact le_of_eq (by ring))
    simp only [sq_abs, avg_add hk hw, avg_mul] at h2
    exact ⟨h1,h2⟩
  rcases le_total 0 (l x) with h|h
  · exact bound x hx h
  · simpa using bound (-x) ((hd.body.symm _).mp hx) (by simpa using h)

end ThreePair
end Segments

