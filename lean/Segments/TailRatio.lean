-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.CapDefs

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false
open Set MeasureTheory
namespace Cap

/-! Section 3, Lemma 3.1. Write `u = (1 - c)^h`, so that `m' = u`.
Let `J` denote the integral called `second` below. Then `J' = c * u`.

For a quotient of two functions vanishing at zero, `ratio_step` transfers
monotonicity and a lower bound from the ratio of their derivatives. Apply
it successively to the following three quotients.

* `A = (1/u - 1)/m` has derivative ratio `h/(1-c)^(2*h+1) ≥ h`.
* `B = (c-m)/m^2` has derivative ratio `A/2 ≥ h/2`.
* `(2*J - m^2)/m^3 = v/m` has derivative ratio `2*B/3 ≥ h/3`.

Only the first quotient needs a right endpoint strictly below one.
The other two use derivative comparisons on the open interval. -/

variable {h : ℕ} {c b : ℝ}

private theorem ratio_step {f g d q : ℝ → ℝ} {L : ℝ}
    (fc : ContinuousOn f (Icc 0 b)) (gc : ContinuousOn g (Icc 0 b))
    (fz : f 0 = 0) (gz : g 0 = 0)
    (df : ∀ x ∈ Ioo 0 b, HasDerivAt f (q x * d x) x)
    (dg : ∀ x ∈ Ioo 0 b, HasDerivAt g (d x) x)
    (dp : ∀ x ∈ Ioo 0 b, 0 < d x)
    (ql : ∀ x ∈ Ioo 0 b, L ≤ q x) (qm : MonotoneOn q (Ioo 0 b)) :
    (∀ x ∈ Ioc 0 b, L ≤ f x / g x) ∧ MonotoneOn (fun x => f x / g x) (Ioc 0 b) := by
  have gm : StrictMonoOn g (Icc 0 b) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := d) (convex_Icc _ _) gc ?_ ?_
    · rw [interior_Icc]
      exact fun x hx => (dg x hx).hasDerivWithinAt
    · rwa [interior_Icc]
  have gp (x : ℝ) (hx : x ∈ Ioc 0 b) : 0 < g x :=
    gz ▸ gm (left_mem_Icc.mpr (hx.1.le.trans hx.2)) ⟨hx.1.le, hx.2⟩ hx.1
  have step (a z : ℝ) (ha : 0 ≤ a) (hz : z ≤ b) (haz : a < z) :
      ∃ u ∈ Ioo a z, f z - f a = q u * (g z - g a) := by
    have sub := Icc_subset_Icc ha hz
    have sub' := Ioo_subset_Ioo ha hz
    obtain ⟨u, hu, e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (fun x => q x * d x)
      haz (fc.mono sub) (fun x hx => df x (sub' hx))
      g d (gc.mono sub) (fun x hx => dg x (sub' hx))
    refine ⟨u, hu, mul_right_cancel₀ (dp u (sub' hu)).ne' ?_⟩
    rw [← e]
    ring
  have origin (x : ℝ) (hx : x ∈ Ioc 0 b) : ∃ u ∈ Ioo 0 x, f x / g x = q u := by
    obtain ⟨u, hu, e⟩ := step 0 x le_rfl hx.2 hx.1
    rw [fz, gz, sub_zero, sub_zero] at e
    exact ⟨u, hu, (div_eq_iff (gp x hx).ne').mpr e⟩
  constructor
  · intro x hx
    obtain ⟨u, hu, e⟩ := origin x hx
    exact e.symm ▸ ql u ⟨hu.1, hu.2.trans_le hx.2⟩
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  obtain ⟨u, hu, e⟩ := origin x hx
  obtain ⟨w, hw, e'⟩ := step x y hx.1.le hy.2 hxy
  have hq := qm ⟨hu.1, hu.2.trans_le hx.2⟩
    ⟨hx.1.trans hw.1, hw.2.trans_le hy.2⟩ (hu.2.trans hw.1).le
  have hge := gm ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy
  dsimp only
  rw [e, le_div_iff₀ (gp y hy)]
  have ex := (div_eq_iff (gp x hx).ne').mp e
  linarith only [ex, e', mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hge.le)]

theorem tail_m_integral (h : ℕ) (c : ℝ) :
    m h c = ∫ y in (0 : ℝ)..c, (1 - y) ^ h := by
  simpa only [m, P, mul_zero, mul_one] using
    (intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := fun y : ℝ => (1 - y) ^ h) c)

theorem tail_m_deriv (h : ℕ) (c : ℝ) : HasDerivAt (m h) ((1 - c) ^ h) c := by
  rw [show m h = fun z => ∫ y in (0 : ℝ)..z, (1 - y) ^ h from funext (tail_m_integral h)]
  have hc : Continuous (fun y : ℝ => (1 - y) ^ h) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem tail_m_continuous (h : ℕ) : Continuous (m h) :=
  continuous_iff_continuousAt.mpr fun x => (tail_m_deriv h x).continuousAt

theorem tail_m_strictMono (h : ℕ) : StrictMonoOn (m h) (Icc 0 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => (1 - x) ^ h)
    (convex_Icc _ _) (tail_m_continuous h).continuousOn
    (fun x _ => (tail_m_deriv h x).hasDerivWithinAt) ?_
  rw [interior_Icc]
  exact fun _ hx => pow_pos (sub_pos.mpr hx.2) _

theorem tail_m_pos (h : ℕ) (hc : c ∈ Ioc 0 1) : 0 < m h c := by
  simpa only [m, zero_mul] using
    tail_m_strictMono h (left_mem_Icc.mpr zero_le_one) ⟨hc.1.le, hc.2⟩ hc.1

private def second (h : ℕ) (c : ℝ) : ℝ := ∫ y in (0 : ℝ)..c, y * (1 - y) ^ h

private theorem second_deriv (h : ℕ) (c : ℝ) :
    HasDerivAt (second h) (c * (1 - c) ^ h) c := by
  have hc : Continuous (fun y : ℝ => y * (1 - y) ^ h) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem second_eq (h : ℕ) (c : ℝ) :
    second h c = c ^ 2 * (∫ x in (0 : ℝ)..1, x * (1 - c * x) ^ h) := by
  have e := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (f := fun y : ℝ => y * (1 - y) ^ h) c
  simp only [mul_zero, mul_one, mul_assoc, intervalIntegral.integral_const_mul] at e
  unfold second
  rw [← e, sq, mul_assoc]

private def diffInv (h : ℕ) (x : ℝ) : ℝ := ((1 - x) ^ h)⁻¹ - 1

private theorem diffInv_deriv (h : ℕ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (diffInv h) ((h : ℝ) / (1 - x) ^ (2*h+1) * (1 - x) ^ h) x := by
  have hp : 0 < 1 - x := sub_pos.mpr hx
  unfold diffInv
  convert (((((hasDerivAt_id' x).const_sub 1).pow h).inv
    (pow_pos hp h).ne').sub_const 1) using 1
  cases h with
  | zero => simp
  | succ n =>
    simp only [Pi.pow_apply]
    simp only [Nat.succ_sub_one, two_mul, pow_add, pow_one]
    field_simp

private theorem first_ratio (h : ℕ) (hb : b < 1) :
    (∀ x ∈ Ioc 0 b, (h : ℝ) ≤ diffInv h x / m h x) ∧
      MonotoneOn (fun x => diffInv h x / m h x) (Ioc 0 b) := by
  refine ratio_step (q := fun x => (h : ℝ) / (1 - x) ^ (2*h+1))
    (d := fun x => (1 - x) ^ h) ?_ (tail_m_continuous h).continuousOn
    (by simp [diffInv]) (by simp [m]) (fun _ hx => diffInv_deriv h (hx.2.trans hb))
    (fun x _ => tail_m_deriv h x) (fun x hx => pow_pos (sub_pos.mpr (hx.2.trans hb)) _) ?_ ?_
  · intro x hx
    exact (diffInv_deriv h (hx.2.trans_lt hb)).continuousAt.continuousWithinAt
  · intro x hx
    apply le_div_iff₀ (pow_pos (sub_pos.mpr (hx.2.trans hb)) _) |>.mpr
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (sub_nonneg.mpr (hx.2.trans hb).le) (sub_le_self _ hx.1.le))
  · intro x hx y hy hxy
    exact div_le_div_of_nonneg_left (by positivity)
      (pow_pos (sub_pos.mpr (hy.2.trans hb)) _)
      (pow_le_pow_left₀ (sub_nonneg.mpr (hy.2.trans hb).le) (sub_le_sub_left hxy 1) _)

private theorem middle_ratio (h : ℕ) :
    (∀ x ∈ Ioc (0 : ℝ) 1, (h : ℝ) / 2 ≤ (x - m h x) / m h x ^ 2) ∧
      MonotoneOn (fun x => (x - m h x) / m h x ^ 2) (Ioc 0 1) := by
  refine ratio_step (q := fun x => diffInv h x / m h x / 2)
    (d := fun x => (2 : ℝ) * m h x * (1 - x) ^ h)
    (continuous_id.sub (tail_m_continuous h)).continuousOn
    ((tail_m_continuous h).pow 2).continuousOn (by simp [m]) (by simp [m]) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hp := tail_m_pos h ⟨hx.1, hx.2.le⟩
    have ht := pow_pos (sub_pos.mpr hx.2) h
    convert (hasDerivAt_id' x).sub (tail_m_deriv h x) using 1
    unfold diffInv
    field_simp
  · intro x _
    simpa using! (tail_m_deriv h x).pow 2
  · intro x hx
    exact mul_pos (mul_pos (by norm_num) (tail_m_pos h ⟨hx.1, hx.2.le⟩))
      (pow_pos (sub_pos.mpr hx.2) _)
  · intro x hx
    exact div_le_div_of_nonneg_right ((first_ratio h hx.2).1 x ⟨hx.1, le_rfl⟩) (by norm_num)
  · intro x hx y hy hxy
    exact div_le_div_of_nonneg_right
      ((first_ratio h hy.2).2 ⟨hx.1, hxy⟩ ⟨hy.1, le_rfl⟩ hxy) (by norm_num)

private theorem final_ratio (h : ℕ) :
    (∀ x ∈ Ioc (0 : ℝ) 1, (h : ℝ) / 3 ≤ (2 * second h x - m h x ^ 2) / m h x ^ 3) ∧
      MonotoneOn (fun x => (2 * second h x - m h x ^ 2) / m h x ^ 3) (Ioc 0 1) := by
  have sc : Continuous (second h) :=
    continuous_iff_continuousAt.mpr fun x => (second_deriv h x).continuousAt
  refine ratio_step (q := fun x => (x - m h x) / m h x ^ 2 * (2 / 3))
    (d := fun x => (3 : ℝ) * m h x ^ 2 * (1 - x) ^ h)
    ((continuous_const.mul sc).sub ((tail_m_continuous h).pow 2)).continuousOn
    ((tail_m_continuous h).pow 3).continuousOn (by simp [m, second]) (by simp [m]) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hp := tail_m_pos h ⟨hx.1, hx.2.le⟩
    convert ((second_deriv h x).const_mul 2).sub ((tail_m_deriv h x).pow 2) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
  · intro x _
    simpa using! (tail_m_deriv h x).pow 3
  · intro x hx
    exact mul_pos (mul_pos (by norm_num) (pow_pos (tail_m_pos h ⟨hx.1, hx.2.le⟩) _))
      (pow_pos (sub_pos.mpr hx.2) _)
  · intro x hx
    linarith only [(middle_ratio h).1 x ⟨hx.1, hx.2.le⟩]
  · intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_right
      ((middle_ratio h).2 ⟨hx.1, hx.2.le⟩ ⟨hy.1, hy.2.le⟩ hxy) (by norm_num)

private theorem ratio_eq (h : ℕ) (hc : c ∈ Ioc 0 1) :
    v h c / m h c = (2 * second h c - m h c ^ 2) / m h c ^ 3 := by
  have hp := tail_m_pos h hc
  have pc : 0 < P h c := pos_of_mul_pos_right hp hc.1.le
  have cp := hc.1
  rw [v, second_eq, m]
  generalize (∫ x in (0 : ℝ)..1, x * (1 - c * x) ^ h) = J
  field_simp

theorem h_mul_m_le_three_mul_v (h : ℕ) (hc : c ∈ Ioc 0 1) :
    (h : ℝ) * m h c ≤ 3 * v h c := by
  have e := (final_ratio h).1 c hc
  rw [← ratio_eq h hc, le_div_iff₀ (tail_m_pos h hc)] at e
  linarith only [e]

theorem monotoneOn_v_div_m (h : ℕ) :
    MonotoneOn (fun c => v h c / m h c) (Ioc 0 1) := by
  intro x hx y hy hxy
  dsimp only
  rw [ratio_eq h hx, ratio_eq h hy]
  exact (final_ratio h).2 hx hy hxy

theorem tail_v_pos (hh : 2 ≤ h) (hc : c ∈ Ioc 0 1) : 0 < v h c := by
  have hp : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  linarith only [mul_pos hp (tail_m_pos h hc), h_mul_m_le_three_mul_v h hc]

theorem antitoneOn_m_div_v (hh : 2 ≤ h) :
    AntitoneOn (fun c => m h c / v h c) (Ioc 0 1) := by
  intro x hx y hy hxy
  have e := (monotoneOn_v_div_m h) hx hy hxy
  dsimp only at e ⊢
  rw [div_le_div_iff₀ (tail_v_pos hh hy) (tail_v_pos hh hx)]
  rw [div_le_div_iff₀ (tail_m_pos h hx) (tail_m_pos h hy)] at e
  linarith only [e]

theorem tail_v_strictMono (hh : 2 ≤ h) : StrictMonoOn (v h) (Icc 0 1) := by
  intro x hx y hy hxy
  have hy' : y ∈ Ioc (0 : ℝ) 1 := ⟨hx.1.trans_lt hxy, hy.2⟩
  rcases hx.1.eq_or_lt with e | hx'
  · subst x
    have vz : v h 0 = 0 := by
      simp [v, P, integral_id]
    rw [vz]
    exact tail_v_pos hh hy'
  have hx0 : x ∈ Ioc (0 : ℝ) 1 := ⟨hx', hx.2⟩
  have e := monotoneOn_v_div_m h hx0 hy' hxy.le
  dsimp only at e
  rw [div_le_div_iff₀ (tail_m_pos h hx0) (tail_m_pos h hy')] at e
  apply lt_of_mul_lt_mul_right _ (tail_m_pos h hx0).le
  exact (mul_lt_mul_of_pos_left (tail_m_strictMono h hx hy hxy)
    (tail_v_pos hh hx0)).trans_le e

theorem tail_m_surj (h : ℕ) {s : ℝ} (hs : s ∈ Icc 0 (m h 1)) :
    ∃ c ∈ Icc (0 : ℝ) 1, m h c = s :=
  intermediate_value_Icc zero_le_one (tail_m_continuous h).continuousOn
    (show s ∈ Icc (m h 0) (m h 1) by simpa only [m, zero_mul] using hs)

theorem tail_m_surj_pos (h : ℕ) {s : ℝ} (hs : s ∈ Ioc 0 (m h 1)) :
    ∃ c ∈ Ioc (0 : ℝ) 1, m h c = s := by
  obtain ⟨c, hc, rfl⟩ := tail_m_surj h ⟨hs.1.le, hs.2⟩
  refine ⟨c, ⟨lt_of_le_of_ne hc.1 ?_, hc.2⟩, rfl⟩
  rintro rfl
  simpa [m] using hs.1

/-- The variance as a function of the unscaled mean of the capped model. -/
def tailV (h : ℕ) (s : ℝ) : ℝ :=
  v h (Function.invFunOn (m h) (Icc 0 1) s)

theorem tailV_m (h : ℕ) (hc : c ∈ Icc 0 1) : tailV h (m h c) = v h c := by
  unfold tailV
  rw [(tail_m_strictMono h).injOn.leftInvOn_invFunOn hc]

theorem tailV_strictMono (hh : 2 ≤ h) : StrictMonoOn (tailV h) (Icc 0 (m h 1)) := by
  intro s hs t ht hst
  obtain ⟨x, hx, rfl⟩ := tail_m_surj h hs
  obtain ⟨y, hy, rfl⟩ := tail_m_surj h ht
  rw [tailV_m h hx, tailV_m h hy]
  exact tail_v_strictMono hh hx hy (((tail_m_strictMono h).lt_iff_lt hx hy).mp hst)

theorem tailV_ratio (h : ℕ) :
    MonotoneOn (fun s => tailV h s / s) (Ioc 0 (m h 1)) := by
  intro s hs t ht hst
  obtain ⟨x, hx, rfl⟩ := tail_m_surj_pos h hs
  obtain ⟨y, hy, rfl⟩ := tail_m_surj_pos h ht
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
  dsimp only
  rw [tailV_m h hx', tailV_m h hy']
  exact monotoneOn_v_div_m h hx hy (((tail_m_strictMono h).le_iff_le hx' hy').mp hst)

theorem tail_second_identity (h : ℕ) (hc : c ∈ Ioc 0 1) :
    2 * (∫ y in (0 : ℝ)..c, y * (1 - y) ^ h) = (1 + v h c) * m h c ^ 2 := by
  have e := ratio_eq h hc
  have hp := tail_m_pos h hc
  field_simp at e
  change 2 * second h c = _
  linarith only [e]

theorem tail_m_le_one (h : ℕ) (hc : c ∈ Ioc 0 1) : m h c ≤ 1 := by
  calc
    m h c = ∫ y in (0 : ℝ)..c, (1 - y) ^ h := tail_m_integral _ _
    _ ≤ ∫ _ in (0 : ℝ)..c, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on hc.1.le
        (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const ?_
      intro y hy
      exact pow_le_one₀ (sub_nonneg.mpr (hy.2.trans hc.2)) (sub_le_self _ hy.1)
    _ ≤ 1 := by simpa using hc.2

end Cap
end Segments
