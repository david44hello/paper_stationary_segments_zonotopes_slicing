-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PairMatch

@[expose] public section
noncomputable section
namespace Segments
namespace Pair

set_option autoImplicit false
open Set MeasureTheory Filter Topology

/-! The dimensionless parameter and the cost on the closed unit interval. -/

variable {n : ℕ} {e a x y q : ℝ}

/-- Sums here use the number of terms, so S_k in §5 is geom (k+1). -/
def geom (k : ℕ) (x : ℝ) := ∑ i ∈ Finset.range k, x ^ i

theorem geom_pos (hn : 0 < n) (hx : 0 ≤ x) : 0 < geom n x := by
  exact Finset.sum_pos' (fun i _ => pow_nonneg hx i)
    ⟨0, Finset.mem_range.mpr hn, by simp⟩

theorem geom_mono (n : ℕ) (hx : 0 ≤ x) (h : x ≤ y) : geom n x ≤ geom n y :=
  Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ hx h _

theorem geom_mul (n : ℕ) (x : ℝ) : geom n x * (1 - x) = 1 - x^n := by
  unfold geom
  rw [← neg_sub x 1, mul_neg, geom_sum_mul, neg_sub]

def ratio (n : ℕ) (e a : ℝ) := (B n e - g n e a) / (B n e + a)
def sigma (n : ℕ) (q : ℝ) := ratio n 1 q
def Q (n : ℕ) (x : ℝ) := 1 - (n + 2 : ℝ) * x^(n+1) / geom (n+2) x
def factor (n : ℕ) (x : ℝ) := (1 - x) / geom n x
def Phi (n : ℕ) (q : ℝ) := q * (n + 1 + q : ℝ)^2 * factor n (sigma n q)

theorem ratio_zero (n : ℕ) (he : 0 < e) : ratio n e 0 = 1 := by
  simp [ratio, g_zero n he, (B_pos n he).ne']

theorem ratio_end (n : ℕ) (he : 0 < e) : ratio n e e = 0 := by
  simp [ratio, g_end n he]

theorem ratio_strictAntiOn (n : ℕ) (he : 0 < e) : StrictAntiOn (ratio n e) (Icc 0 e) := by
  intro x hx y hy h
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left (sub_nonneg.mpr (g_spec n he hy).1.2)
    (add_pos_of_pos_of_nonneg (B_pos n he) hx.1) (add_le_add_right h.le _))
    (div_lt_div_of_pos_right (sub_lt_sub_left (g_strictMonoOn n he hx hy h) _)
      (add_pos_of_pos_of_nonneg (B_pos n he) hx.1))

theorem ratio_mem (n : ℕ) (he : 0 < e) (ha : a ∈ Icc 0 e) : ratio n e a ∈ Icc 0 1 := by
  have h := (ratio_strictAntiOn n he).antitoneOn
  exact ⟨(ratio_end n he) ▸ h ha (right_mem_Icc.mpr he.le) ha.2,
    (ratio_zero n he) ▸ h (left_mem_Icc.mpr he.le) ha ha.1⟩

theorem ratio_mem_open (n : ℕ) (he : 0 < e) (ha : a ∈ Ioo 0 e) : ratio n e a ∈ Ioo 0 1 := by
  have h := ratio_strictAntiOn n he
  have ha' := Ioo_subset_Icc_self ha
  exact ⟨(ratio_end n he) ▸ h ha' (right_mem_Icc.mpr he.le) ha.2,
    (ratio_zero n he) ▸ h (left_mem_Icc.mpr he.le) ha' ha.1⟩

theorem sigma_continuousOn (n : ℕ) : ContinuousOn (sigma n) (Icc 0 1) :=
  (continuousOn_const.sub (g_continuousOn n one_pos)).div
    (continuousOn_const.add continuousOn_id) fun _ hx =>
      (add_pos_of_pos_of_nonneg (B_pos n one_pos) hx.1).ne'

theorem sigma_surjOn (n : ℕ) : SurjOn (sigma n) (Icc 0 1) (Icc 0 1) := by
  have h := intermediate_value_Icc' zero_le_one (sigma_continuousOn n)
  rw [show sigma n 1 = 0 from ratio_end n one_pos, show sigma n 0 = 1 from ratio_zero n one_pos] at h
  exact h

private theorem primitive_ratio (n : ℕ) (he : 0 < e) (ha : a ∈ Icc 0 e) :
    (ratio n e a)^(n+1) * (B n e + e - ratio n e a * (B n e + a)) = e - a := by
  have h := (g_spec n he ha).2
  unfold inner outer at h
  have hp := sub_right_inj.mp h
  unfold P at hp
  have hb := add_pos_of_pos_of_nonneg (B_pos n he) ha.1
  have hm : ratio n e a * (B n e + a) = B n e - g n e a := div_mul_cancel₀ _ hb.ne'
  apply mul_left_cancel₀ (pow_pos hb (n+1)).ne'
  rw [← mul_assoc, ← mul_pow, mul_comm (B n e + a), hm]
  have hc := (div_left_inj₀ (by positivity : (n + 2 : ℝ) ≠ 0)).mp hp
  rw [hc]
  ring

theorem Q_ratio (n : ℕ) (he : 0 < e) (ha : a ∈ Icc 0 e) : Q n (ratio n e a) = a / e := by
  by_cases h : a = 0
  · subst a
    simp [ratio_zero n he, Q, geom, show (n + 2 : ℝ) ≠ 0 by positivity]
  let s := ratio n e a
  have hs : s < 1 := by
    rw [← ratio_zero n he]
    exact ratio_strictAntiOn n he (left_mem_Icc.mpr he.le) ha (lt_of_le_of_ne ha.1 (Ne.symm h))
  have hG := geom_pos (by omega : 0 < n+2) (ratio_mem n he ha).1
  have hp : s^(n+1) * (B n e + e - s * (B n e + a)) = e - a := primitive_ratio n he ha
  change 1 - (n + 2 : ℝ) * s^(n+1) / geom (n+2) s = a / e
  change 0 < geom (n+2) s at hG
  field_simp
  apply mul_right_cancel₀ (sub_pos.mpr hs).ne'
  have hg := geom_mul (n+2) s
  rw [show n + 2 = (n + 1) + 1 from rfl, pow_succ s (n+1)] at hg
  unfold B at hp
  linear_combination (e - a) * hg - hp

theorem Q_sigma (n : ℕ) (hq : q ∈ Icc 0 1) : Q n (sigma n q) = q := by
  simpa [sigma] using Q_ratio n one_pos hq

theorem sigma_Q (n : ℕ) (hx : x ∈ Icc 0 1) : sigma n (Q n x) = x := by
  obtain ⟨q, hq, rfl⟩ := sigma_surjOn n hx
  rw [Q_sigma n hq]

theorem Q_strictAntiOn (n : ℕ) : StrictAntiOn (Q n) (Icc 0 1) := by
  intro x hx y hy h
  obtain ⟨u, hu, rfl⟩ := sigma_surjOn n hx
  obtain ⟨v, hv, rfl⟩ := sigma_surjOn n hy
  rw [Q_sigma n hu, Q_sigma n hv]
  exact lt_of_not_ge fun huv => h.not_ge ((ratio_strictAntiOn n one_pos).antitoneOn hu hv huv)

theorem sigma_div (n : ℕ) (he : 0 < e) (ha : a ∈ Icc 0 e) :
    sigma n (a/e) = (B n e - g n e a) / (B n e + a) := by
  rw [← Q_ratio n he ha, sigma_Q n (ratio_mem n he ha)]
  rfl

theorem sigma_mem (n : ℕ) (hq : q ∈ Icc 0 1) : sigma n q ∈ Icc 0 1 := ratio_mem n one_pos hq

theorem sigma_strictAntiOn (n : ℕ) : StrictAntiOn (sigma n) (Icc 0 1) := ratio_strictAntiOn n one_pos

theorem factor_nonneg (hn : 0 < n) (hx : x ∈ Icc 0 1) : 0 ≤ factor n x :=
  div_nonneg (sub_nonneg.mpr hx.2) (geom_pos hn hx.1).le

theorem factor_strictAntiOn (hn : 0 < n) : StrictAntiOn (factor n) (Icc 0 1) := by
  intro x hx y hy h
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left (sub_nonneg.mpr hy.2)
    (geom_pos hn hx.1) (geom_mono n hx.1 h.le))
    (div_lt_div_of_pos_right (sub_lt_sub_left h _) (geom_pos hn hx.1))

theorem Phi_nonneg (hn : 0 < n) (hq : q ∈ Icc 0 1) : 0 ≤ Phi n q :=
  mul_nonneg (mul_nonneg hq.1 (sq_nonneg _)) (factor_nonneg hn (sigma_mem n hq))

theorem Phi_zero (n : ℕ) : Phi n 0 = 0 := by simp [Phi]

theorem Phi_one (hn : 0 < n) : Phi n 1 = (n + 2 : ℝ)^2 := by
  have hg : geom n 0 = 1 := by simpa [zero_pow hn.ne'] using geom_mul n 0
  simp [Phi, sigma, ratio_end n one_pos, factor, hg]
  ring

theorem Phi_strictMonoOn (hn : 0 < n) : StrictMonoOn (Phi n) (Icc 0 1) := by
  intro x hx y hy h
  have hf := factor_strictAntiOn hn (sigma_mem n hy) (sigma_mem n hx) (sigma_strictAntiOn n hx hy h)
  have hxy : (n + 1 + x : ℝ)^2 ≤ (n + 1 + y : ℝ)^2 :=
    pow_le_pow_left₀ (add_nonneg (by positivity) hx.1) (by gcongr) 2
  have hy' := hx.1.trans_lt h
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul h.le hxy (sq_nonneg _) hy.1) (factor_nonneg hn (sigma_mem n hx)))
    (mul_lt_mul_of_pos_left hf (by positivity))

theorem Phi_monotoneOn (hn : 0 < n) : MonotoneOn (Phi n) (Icc 0 1) :=
  (Phi_strictMonoOn hn).monotoneOn

theorem Phi_continuousOn (hn : 0 < n) : ContinuousOn (Phi n) (Icc 0 1) := by
  have hf : ContinuousOn (factor n) (Icc 0 1) := by
    apply (continuousOn_const.sub continuousOn_id).div
    · unfold geom
      fun_prop
    · exact fun _ hx => (geom_pos hn hx.1).ne'
  exact ContinuousOn.mul (by fun_prop) (hf.comp (sigma_continuousOn n) fun _ => sigma_mem n)

theorem Phi_integrableOn (hn : 0 < n) : IntegrableOn (Phi n) (Icc 0 1) :=
  (Phi_continuousOn hn).integrableOn_Icc

/-- The paper's J, written without differentiating the radial profile. -/
theorem jacobian (n : ℕ) (he : 0 < e) (ha : a ∈ Ioo 0 e) (r : ℝ) :
    g n e a / a * deriv (g n e) a * r^n = (r / ratio n e a)^n := by
  have hg := g_mem n he ha
  have h₁ := hg.1
  have h₂ := sub_pos.mpr hg.2
  have h₃ := ha.1
  have h₄ := add_pos (B_pos n he) ha.1
  rw [(g_deriv n he ha).deriv, ratio, div_pow, div_pow]
  field_simp

end Pair
end Segments
