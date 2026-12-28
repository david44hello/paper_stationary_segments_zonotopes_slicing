-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PairIntegral

@[expose] public section
noncomputable section
namespace Segments
namespace Pair

set_option autoImplicit false
open Set MeasureTheory Filter Topology

/-! The integral with an unpaired outer tail and its full-pairing specialization. -/

variable {n : ℕ} {L p b e x : ℝ} {R m : ℝ → ℝ}

/-- The extension by the endpoint values. In particular, the cost at all inner
points vanishes. On the unpaired tail this function is not used. -/
def kernel (n : ℕ) (q : ℝ) := Phi n (max 0 (min 1 q))

theorem clamp_mem (q : ℝ) : max 0 (min 1 q) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem kernel_nonneg (hn : 0 < n) (q : ℝ) : 0 ≤ kernel n q := Phi_nonneg hn (clamp_mem q)

theorem kernel_eq (n : ℕ) {q : ℝ} (hq : q ∈ Icc 0 1) : kernel n q = Phi n q := by
  rw [kernel, min_eq_right hq.2, max_eq_right hq.1]

theorem kernel_zero (n : ℕ) {q : ℝ} (hq : q ≤ 0) : kernel n q = 0 := by
  rw [kernel, max_eq_left ((min_le_right _ _).trans hq), Phi_zero]

theorem kernel_mono (hn : 0 < n) : Monotone (kernel n) :=
  fun _ _ h => Phi_monotoneOn hn (clamp_mem _) (clamp_mem _) (by gcongr)

theorem kernel_continuous (hn : 0 < n) : Continuous (kernel n) := by
  exact (Phi_continuousOn hn).comp_continuous
    (f := fun q : ℝ => max 0 (min 1 q)) (by fun_prop) clamp_mem

theorem kernel_le (hn : 0 < n) (q : ℝ) : kernel n q ≤ (n + 2 : ℝ)^2 :=
  (Phi_monotoneOn hn (clamp_mem q) (right_mem_Icc.mpr zero_le_one)
    (clamp_mem q).2).trans_eq (Phi_one hn)

def cost (n : ℕ) (p b e : ℝ) (R : ℝ → ℝ) (x : ℝ) :=
  x^(n-2) * (p^2 * e^3 * kernel n ((b - R x)/e))

theorem cost_on_band (n : ℕ) (p : ℝ) (he : 0 < e) (hx : x ∈ band L b e R) :
    cost n p b e R x = x^(n-2) * (p^2 * e^3 * Phi n ((b - R x)/e)) := by
  rw [cost, kernel_eq n ⟨div_nonneg hx.2.1.le he.le, (div_le_one he).mpr hx.2.2.le⟩]

theorem Ray.integrable_cost (h : Ray L p R m) (hn : 0 < n) (he : 0 < e) (b : ℝ) :
    IntegrableOn (cost n p b e R) (Ioo 0 L) := by
  have hc : ContinuousOn (cost n p b e R) (Ioo 0 L) := by
    unfold cost
    have := continuous_interior h.concave
    have := kernel_continuous hn
    fun_prop
  let C := L^(n-2) * (p^2 * e^3 * (n + 2 : ℝ)^2)
  have hC : IntegrableOn (fun _ => C) (Ioo 0 L) := integrableOn_const
  refine Integrable.mono' hC (hc.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx' := hx.1
  have hL := hx'.trans hx.2
  have hk := kernel_nonneg hn ((b - R x)/e)
  rw [Real.norm_eq_abs, cost, abs_of_nonneg (by positivity)]
  exact mul_le_mul (pow_le_pow_left₀ hx'.le hx.2.le _)
    (mul_le_mul_of_nonneg_left (kernel_le hn _) (by positivity)) (by positivity) (by positivity)

/-- Outer tail, including the single possible threshold point. -/
def tail (L b e : ℝ) (R : ℝ → ℝ) := {x | x ∈ Ioo 0 L ∧ e ≤ b - R x}

theorem measurableSet_tail (hR : ConcaveOn ℝ (Icc 0 L) R) (b e : ℝ) :
    MeasurableSet (tail L b e R) := by
  let U := {x | x ∈ Ioo 0 L ∧ b - R x < e}
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hc := (continuous_interior hR).continuousAt (isOpen_Ioo.mem_nhds hx.1)
    exact inter_mem (isOpen_Ioo.mem_nhds hx.1) ((hc.const_sub b) (gt_mem_nhds hx.2))
  rw [show tail L b e R = Ioo 0 L \ U by ext; simp [tail, U]; tauto]
  exact measurableSet_Ioo.diff hU.measurableSet

theorem signed_nonpos (n : ℕ) (m : ℝ → ℝ) (hx : 0 ≤ x) (hb : b ≤ R x) :
    signed n b R m x ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx _)
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) (sq_nonneg _))

/-- Integration over the entire ray, retaining the possible unpaired tail. -/
theorem Ray.integral_le_with_tail (h : Ray L p R m) (hn : 2 ≤ n) (he : 0 < e)
    (hB : b + B n e ≤ R 0) :
    (∫ x in Icc 0 L, signed n b R m x) ≤
      (∫ x in band L b e R, x^(n-2) * (p^2 * e^3 * Phi n ((b - R x)/e))) +
      ∫ x in tail L b e R, signed n b R m x := by
  have hs := (isOpen_band h.concave b e).measurableSet
  have ht := measurableSet_tail h.concave b e
  have hF := h.integrable_signed n b
  have hC := h.integrable_cost (by omega : 0 < n) he b
  let A := (band L b e R).indicator (cost n p b e R)
  let T := (tail L b e R).indicator (signed n b R m)
  have hA : IntegrableOn A (Ioo 0 L) := hC.indicator hs
  have hT : IntegrableOn T (Ioo 0 L) := hF.indicator ht
  rw [integral_Icc_eq_integral_Ioo]
  refine (h.integral_le_of_majorant hn he hB hF (hA.add hT) ?_ ?_ ?_).trans_eq ?_
  · intro x hx
    simp only [Pi.add_apply, A, T, indicator_of_notMem hx.2, zero_add]
    by_cases ht' : x ∈ tail L b e R
    · rw [indicator_of_mem ht']
    rw [indicator_of_notMem ht']
    apply signed_nonpos n m hx.1.1.le
    by_contra! h'
    exact hx.2 ⟨hx.1, sub_pos.mpr h', lt_of_not_ge fun he' => ht' ⟨hx.1, he'⟩⟩
  · intro x _ hx
    have hx' : x ∉ band L b e R := fun h' => hx.not_gt (sub_pos.mp h'.2.1)
    have hx'' : x ∉ tail L b e R := fun h' => hx.not_gt (sub_pos.mp (he.trans_le h'.2))
    simp [A, T, hx', hx'']
  · intro x hx
    have hx' : x ∉ tail L b e R := fun h' => hx.2.2.not_ge h'.2
    simp [A, T, hx, hx', cost_on_band n p he hx]
  · have hs' : band L b e R ⊆ Ioo 0 L := fun _ hx => hx.1
    have ht' : tail L b e R ⊆ Ioo 0 L := fun _ hx => hx.1
    simp only [Pi.add_apply]
    rw [integral_add hA hT]
    unfold A T
    rw [setIntegral_indicator hs, setIntegral_indicator ht, inter_eq_self_of_subset_right hs',
      inter_eq_self_of_subset_right ht']
    exact congrArg (· + _) (setIntegral_congr_fun hs fun _ hx => cost_on_band n p he hx)

/-- Full pairing, with zero cost above the threshold. It suffices to
check the minimum level at the boundary. -/
theorem Ray.integral_le (h : Ray L p R m) (hn : 2 ≤ n) (he : 0 < e)
    (hB : b + B n e ≤ R 0) (hmin : b - e ≤ R L) :
    (∫ x in Icc 0 L, x^(n-2) * ((b - R x) * m x^2)) ≤
      ∫ x in Icc 0 L, x^(n-2) * (p^2 * e^3 * kernel n ((b - R x)/e)) := by
  have hb := (lt_add_of_pos_right _ (B_pos n he)).trans_le hB
  rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
  apply h.integral_le_of_majorant hn he hB (h.integrable_signed n b)
    (h.integrable_cost (by omega) he b)
  · intro x hx
    have hlt := interior_gt_min h.concave hx.1 ((sub_lt_self b he).trans hb) hmin
    have hbx : b ≤ R x := le_of_not_gt fun hg => hx.2 ⟨hx.1, sub_pos.mpr hg, by linarith⟩
    rw [cost, kernel_zero n (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbx) he.le),
      mul_zero, mul_zero]
    exact signed_nonpos n m hx.1.1.le hbx
  · intro x _ hx
    rw [cost, kernel_zero n (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.le) he.le),
      mul_zero, mul_zero]
  · exact fun _ hx => (cost_on_band n p he hx).ge

end Pair
end Segments
