-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Primary
public import Segments.PeakRound

@[expose] public section
noncomputable section
namespace Segments
namespace Peak

set_option autoImplicit false

open Set MeasureTheory Chord Chord.Stats

/-! §9, prescribed-peak pairing in ambient dimension four. The base
dimension is three. Only the lower endpoint of the peak interval is
needed for these estimates. -/

def D : ℝ := 3 / 5
def d : ℝ := 1 - D
def δ (ρ₀ : ℝ) : ℝ := min (11 / 40) ((ρ₀ - d) / (6 * D))
def B (ρ₀ : ℝ) : ℝ := d + D * δ ρ₀

/-- The error E_* before quadrature in (fourrad). -/
def E (c ρ₀ : ℝ) : ℝ :=
  9 * Cap.m 3 c * D^3 * (δ ρ₀)^4 *
    ∫ q in Icc 0 1, Pair.Phi 4 q * (1 - Cap.m 3 c * δ ρ₀ * (1 - q))^2

theorem high_D : High.D ((↑(3 : ℕ) : ℝ) + 1) = D := by norm_num [High.D, D]
theorem d_eq : d = 2 / 5 := by norm_num [d, D]
theorem D_pos : 0 < D := by norm_num [D]
theorem D_lt_one : D < 1 := by norm_num [D]

variable {ρ₀ ρ c b : ℝ} {Q : Set (Vec 3)} {m r : Vec 3 → ℝ}

theorem delta_pos (hρ : 1 ≤ ρ₀) : 0 < δ ρ₀ := by
  have h : 0 < ρ₀ - d := by rw [d_eq]; linarith
  exact lt_min (by norm_num) (div_pos h (mul_pos (by norm_num) D_pos))

theorem delta_le (ρ₀ : ℝ) : δ ρ₀ ≤ 1 / 3 :=
  (min_le_left _ _).trans (by norm_num)

theorem B_pos (hρ : 1 ≤ ρ₀) : 0 < B ρ₀ :=
  add_pos (sub_pos.mpr D_lt_one) (mul_pos D_pos (delta_pos hρ))

theorem B_sq (hρ : 1 ≤ ρ₀) : B ρ₀ ^ 2 ≤ 2 * d^2 := by
  have h : B ρ₀ ≤ d + D * (11/40) :=
    add_le_add_right (mul_le_mul_of_nonneg_left (min_le_left _ _) D_pos.le) _
  exact (pow_le_pow_left₀ (B_pos hρ).le h 2).trans (by norm_num [d, D])

theorem peak_gap (hpeak : ρ₀ ≤ ρ) : 5 * D * δ ρ₀ ≤ ρ - B ρ₀ := by
  have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 6) D_pos)).mp
    (show δ ρ₀ ≤ (ρ₀ - d) / (6 * D) from min_le_right _ _)
  unfold B
  linarith only [h, hpeak]

theorem I0_pos : 0 < I0 := by norm_num [I0]
theorem I1_neg : I1 < 0 := by norm_num [I1]
theorem I2_pos : 0 < I2 := by norm_num [I2]

theorem E_nonneg (hc : c ∈ Ioc 0 1) (ρ₀ : ℝ) : 0 ≤ E c ρ₀ := by
  have hm := Cap.tail_m_pos 3 hc
  have hD := D_pos
  unfold E
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc
    (fun _ hq => mul_nonneg (Pair.Phi_nonneg (by decide) hq) (sq_nonneg _)))

/-- Endpoint version for rectangle tests. The negative linear term uses
the lower value of m, and the other occurrences use the upper value. -/
theorem E_le_of_bounds (hc : c ∈ Ioc 0 1) (hρ : 1 ≤ ρ₀) {mLo mHi : ℝ}
    (hl : mLo ≤ Cap.m 3 c) (hu : Cap.m 3 c ≤ mHi) :
    E c ρ₀ ≤ 9 * mHi * D^3 * (δ ρ₀)^4 *
      (I0 + I1 * (mLo * δ ρ₀) + I2 * (mHi * δ ρ₀)^2) := by
  have hm := Cap.tail_m_pos 3 hc
  have hm' := hm.trans_le hu
  have hδ := delta_pos hρ
  have hD := D_pos
  have hz := (mul_pos hm hδ).le
  have h := integral_le hz
  have hi : 0 ≤ I0 + I1 * (Cap.m 3 c * δ ρ₀) + I2 * (Cap.m 3 c * δ ρ₀)^2 :=
    le_trans (setIntegral_nonneg measurableSet_Icc
      (fun _ hq => mul_nonneg (Pair.Phi_nonneg (by decide) hq) (sq_nonneg _))) h
  unfold E
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  refine mul_le_mul (by gcongr) ?_ hi (by positivity)
  exact add_le_add
    (add_le_add_right (mul_le_mul_of_nonpos_left
      (mul_le_mul_of_nonneg_right hl hδ.le) I1_neg.le) _)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz
      (mul_le_mul_of_nonneg_right hu hδ.le) _) I2_pos.le)

theorem E_le (hc : c ∈ Ioc 0 1) (hρ : 1 ≤ ρ₀) :
    E c ρ₀ ≤ 9 * Cap.m 3 c * D^3 * (δ ρ₀)^4 *
      (I0 + I1 * (Cap.m 3 c * δ ρ₀) + I2 * (Cap.m 3 c * δ ρ₀)^2) :=
  E_le_of_bounds hc hρ le_rfl le_rfl

/-- Equation (fourrad) for the actual chord midpoint and radius. -/
theorem fourrad (hd : Chord.Data Q m r b) (hb : 0 < b)
    (H : Cap.Matched Q (residual Q r D) c) (hρ : 1 ≤ ρ₀) (hpeak : ρ₀ ≤ R Q r 0) :
    B ρ₀ * avg Q (fun x => m x^2) ≤ s Q m r + u Q r * E c ρ₀ := by
  have hmin (x : Vec 3) (hx : x ∈ Q) : d ≤ R Q r x := by
    calc
      d ≤ d + D * residual Q r D x :=
        le_add_of_nonneg_right (mul_nonneg D_pos.le (H.data.nonneg x hx))
      _ = R Q r x := recover D_pos x
  have hpc : δ ρ₀ ≤ ((R Q r 0 - d)/D) / ((↑(3 : ℕ) : ℝ) + 3) := by
    rw [le_div_iff₀ (by positivity), le_div_iff₀ D_pos]
    have h := peak_gap hpeak
    unfold B at h
    norm_num
    linarith only [h]
  have hrad := Radial.hrad hd H.dim hb D_pos (delta_pos hρ) hpc hmin
  have he (x : Vec 3) : (R Q r x - d) / D = residual Q r D x := by
    rw [div_eq_iff D_pos.ne']
    unfold d
    linarith only [recover (Q := Q) (r := r) D_pos x]
  simp_rw [he] at hrad
  have h := H.pair_radial_weighted D_pos (delta_pos hρ) (delta_le ρ₀)
    (show (avg Q r)^2 = 3 * u Q r by unfold u; ring) hrad
  simpa only [show 3 * (↑(3 : ℕ) : ℝ) = 9 by norm_num, B, E] using h

/-- The prescribed-peak estimate with the integral eliminated. -/
theorem fourrad_bound (hd : Chord.Data Q m r b) (hb : 0 < b)
    (H : Cap.Matched Q (residual Q r D) c) (hρ : 1 ≤ ρ₀) (hpeak : ρ₀ ≤ R Q r 0) :
    B ρ₀ * avg Q (fun x => m x^2) ≤ s Q m r + u Q r *
      (9 * Cap.m 3 c * D^3 * (δ ρ₀)^4 *
        (I0 + I1 * (Cap.m 3 c * δ ρ₀) + I2 * (Cap.m 3 c * δ ρ₀)^2)) :=
  (fourrad hd hb H hρ hpeak).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (E_le H.param hρ) (by unfold u; positivity)) _)

/-- The cubic-minus-square cap comparison in base dimension three. -/
theorem s_le (hd : Chord.Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hi : cov (band Q m r) = 1) (H : Cap.Matched Q (residual Q r D) c) :
    s Q m r ≤ t Q r - u Q r * (Cap.F 3 c d D 3 - Cap.F 3 c d D 2) := by
  have h := H.F3_sub_F2_le (sub_nonneg.mpr D_lt_one.le) D_pos.le
  simp_rw [recover D_pos] at h
  have he : (fun x => R Q r x ^ 3 - R Q r x ^ 2) =
      (fun x => 0 + 1*(R Q r x-1) + 2*(R Q r x-1)^2 + 1*(R Q r x-1)^3) := by
    funext x
    ring
  rw [he, cubic hd hb] at h
  have hu : 0 ≤ u Q r := by unfold u; positivity
  unfold d
  linarith only [basic hd hb hK hi, t_eq hd hb, mul_le_mul_of_nonneg_left h hu]

/-- Equation (fourline), using the stationarity identity in the form
provided by `Chord.Stats.ell_eq`. -/
theorem fourline (hd : Chord.Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hi : cov (band Q m r) = 1)
    (hell : (cov Q - 1).trace = 3 * t Q r - avg Q (fun x => m x^2))
    (H : Cap.Matched Q (residual Q r D) c) (hρ : 1 ≤ ρ₀) (hpeak : ρ₀ ≤ R Q r 0) :
    (3 - 1 / B ρ₀) * t Q r +
      u Q r * (Cap.F 3 c d D 3 - Cap.F 3 c d D 2 - E c ρ₀) / B ρ₀ ≤
        (cov Q - 1).trace := by
  have hp := B_pos hρ
  rw [hell]
  field_simp
  linarith only [fourrad hd hb H hρ hpeak, s_le hd hb hK hi H]

/-- Equation (fourfloor) with α represented by the loss of the chord data. -/
theorem fourfloor (hd : Chord.Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hi : cov (band Q m r) = 1)
    (H : Cap.Matched Q (residual Q r D) c) (hρ : 1 ≤ ρ₀) (hpeak : ρ₀ ≤ R Q r 0) :
    4 * u Q r * (B ρ₀)^2 + (u Q r)^2 *
      (4/5 * Cap.F 3 c d D 5 - 4 * (B ρ₀)^2 * (Cap.F 3 c d D 3 + 2 * E c ρ₀)) ≤
        loss Q m r := by
  have hB := B_pos hρ
  have hz : 0 < z Q r := by
    rw [matched_width H D_pos]
    exact mul_pos (sq_pos_of_pos D_pos) (Cap.tail_v_pos H.dim H.param)
  let ε := E c ρ₀ / (B ρ₀ * z Q r)
  have hM : avg Q (fun x => m x^2) ≤ s Q m r / B ρ₀ + ε * u Q r * z Q r := by
    unfold ε
    field_simp
    linarith only [fourrad hd hb H hρ hpeak]
  refine le_trans (le_of_eq ?_) (loss_floor hd hb hK hi H D_pos D_lt_one hB (B_sq hρ) hM)
  unfold ε d
  field_simp
  ring

end Peak
end Segments
