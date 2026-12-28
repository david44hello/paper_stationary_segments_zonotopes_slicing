-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.CapUpper
public import Segments.CapCost

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
namespace Cap

variable {h : ℕ} {Q : Set (Vec h)} {f : Vec h → ℝ} {c : ℝ}

theorem expect_const_mul (h : ℕ) (c r : ℝ) (g : ℝ → ℝ) :
    expect h c (fun x => r * g x) = r * expect h c g := by
  simp only [expect, mul_assoc, intervalIntegral.integral_const_mul]
  ring

/-- The survival formula v is the centered second moment of the normalized law. -/
theorem expect_variance (h : ℕ) (hc : c ∈ Icc 0 1) :
    expect h c (fun x => (x - 1) ^ 2) = v h c := by
  rw [show (fun x : ℝ => (x - 1) ^ 2) = fun x => (x ^ 2 - 2 * x) - (-1) by
    funext x; ring]
  rw [expect_sub h c (φ := fun x => x ^ 2 - 2 * x) (ψ := fun _ => -1)
    (by fun_prop) (by fun_prop),
    expect_sub h c (φ := fun x => x ^ 2) (ψ := fun x => 2 * x)
    (by fun_prop) (by fun_prop), expect_sq h hc,
    expect_const_mul h c 2 (fun x => x), expect_id h hc, expect_const h hc]
  ring

@[simp] theorem cut_one (h : ℕ) : 1 / P h 1 = (h : ℝ) + 1 := by
  simp

theorem expect_cube_one (h : ℕ) :
    expect h 1 (fun x => x ^ 3) =
      6 * ((h : ℝ) + 1) ^ 2 / (((h : ℝ) + 2) * ((h : ℝ) + 3)) := by
  have e : (∫ x in (0 : ℝ)..1, x ^ 2 * (1 - 1 * x) ^ h) =
      P h 1 - 2 * P (h + 1) 1 + P (h + 2) 1 := by
    unfold P
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [pow_add _ h 2, pow_succ]
    ring
  rw [expect_pow h (right_mem_Icc.mpr zero_le_one) 3 (by decide)]
  rw [show 3 - 1 = (2 : ℕ) by decide, e, P_one, P_one, P_one]
  push_cast
  rw [show (h : ℝ) + 1 + 1 = h + 2 by ring, show (h : ℝ) + 2 + 1 = h + 3 by ring]
  field_simp
  ring

/-- The uncapped survival dominates in convex order. A constant, evaluated
at the crossing, integrates to zero against the difference. -/
theorem Profile.upper_compare (H : Profile Q f) (hh : 0 < h) {g k : ℝ → ℝ}
    (hg : ∀ a ∈ Icc 0 ((h : ℝ) + 1), HasDerivAt g (k a) a)
    (hk : MonotoneOn k (Ici 0)) :
    avg Q (fun x => g (f x)) ≤ expect h 1 g := by
  have hc : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hT : 0 ≤ (h : ℝ) + 1 := by positivity
  have hi : IntegrableOn k (Ioc 0 ((h : ℝ) + 1)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact hk.mono (fun _ hx => hx.1)
  rw [H.avg_layer (H.peak_upper hh) hg hi, expect_layer h hc (cut_one h).le hg hi,
    add_le_add_iff_left, ← sub_nonpos, ← H.integral_mul_diff 1 hi]
  obtain ⟨t, ht, hl, hr⟩ := H.crossing hh hc
  have hu : IntegrableOn (fun _ : ℝ => k t) (Ioc 0 ((h : ℝ) + 1)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have he := H.integral_mul_diff 1 hu
  rw [integral_const_mul (k t) (S Q f), integral_const_mul (k t) (survival h 1),
    H.int_S (H.peak_upper hh), int_survival h hc (cut_one h).le, sub_self] at he
  refine le_trans (integral_mono_ae (H.int_mul_diff 1 hi) (H.int_mul_diff 1 hu) ?_) he.le
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rcases lt_trichotomy x t with hxt|rfl|htx
  · exact mul_le_mul_of_nonneg_right (hk hx.1.le ht.1 hxt.le) (hl x hx.1 hxt)
  · exact le_rfl
  · exact mul_le_mul_of_nonpos_right (hk ht.1 hx.1.le htx.le)
      (hr x htx (hx.2.trans_eq (cut_one h).symm))

theorem Profile.variance_le (H : Profile Q f) (hh : 0 < h) :
    avg Q (fun x => (f x - 1) ^ 2) ≤ (h : ℝ) / (h + 2) := by
  have hc : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  rw [← v_one, ← expect_variance h hc]
  apply H.upper_compare hh (g := fun x => (x - 1) ^ 2) (k := fun x => 2 * x - 2)
  · intro x _
    convert ((hasDerivAt_id' x).sub_const 1).pow 2 using 1
    norm_num; ring
  · intro x _ y _ hxy
    dsimp only
    linarith

theorem Profile.cube_le_six (H : Profile Q f) (hh : 0 < h) :
    avg Q (fun x => f x ^ 3) ≤ 6 := by
  have hm : MonotoneOn (fun x : ℝ => 3 * x ^ 2) (Ici 0) := by
    intro x hx y _ hxy
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) (by norm_num)
  refine (H.upper_compare hh (g := fun x => x ^ 3) (fun x _ => ?_) hm).trans ?_
  · simpa using hasDerivAt_pow 3 x
  rw [expect_cube_one, div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) h]

theorem Profile.exists_matched_of_pos (H : Profile Q f) (hh : 2 ≤ h)
    (hv : 0 < avg Q (fun x => (f x - 1) ^ 2)) :
    ∃ c, Matched Q f c :=
  exists_matched hh ⟨H, hv, H.variance_le (by omega)⟩

end Cap
end Segments
