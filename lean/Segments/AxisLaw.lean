-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.AxisEnvelope

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false
namespace Axis

/-! Weighted one-dimensional integrals. The density need not be normalized. -/

abbrev unitI := Icc (0:ℝ) 1
def moment (f A : ℝ → ℝ) := ∫ x in unitI, f x * A x
def cone (n : ℕ) (w : ℝ) := (1-w)^n
def sq (V w : ℝ) := V*w^2

variable {f g A B : ℝ → ℝ} {V v q a : ℝ}

theorem cone_int (n : ℕ) : IntegrableOn (cone n) unitI :=
  ContinuousOn.integrableOn_compact isCompact_Icc (by unfold cone; fun_prop)

theorem moment_const (f : ℝ → ℝ) (c : ℝ) :
    moment f (fun _ => c) = (∫ w in unitI, f w)*c := integral_mul_const _ _

theorem moment_mono (hf : IntegrableOn f unitI) (hn : ∀ w ∈ unitI, 0 ≤ f w)
    (hA : Continuous A) (hB : Continuous B) (h : ∀ w ∈ unitI, A w ≤ B w) :
    moment f A ≤ moment f B :=
  setIntegral_mono_on (hf.mul_continuousOn hA.continuousOn isCompact_Icc)
    (hf.mul_continuousOn hB.continuousOn isCompact_Icc) measurableSet_Icc
    fun w hw => mul_le_mul_of_nonneg_left (h w hw) (hn w hw)

theorem moment_mul (f A : ℝ → ℝ) (c : ℝ) :
    moment f (fun w => c * A w) = c * moment f A := by
  simp only [moment, ← integral_const_mul]
  congr 1
  ext w
  ring

/-- Cross multiplication avoids divisions at the endpoints or at zeros of either weight. -/
theorem compare_ratio (hf : IntegrableOn f unitI) (hg : IntegrableOn g unitI)
    (hA : Continuous A) (hB : Continuous B)
    (hfg : ∀ x ∈ unitI, ∀ y ∈ unitI, x ≤ y → f x*g y ≤ f y*g x)
    (hAB : ∀ x ∈ unitI, ∀ y ∈ unitI, x ≤ y → A x*B y ≤ A y*B x) :
    moment g A * moment f B ≤ moment f A * moment g B := by
  have hfa := hf.mul_continuousOn hA.continuousOn isCompact_Icc
  have hfb := hf.mul_continuousOn hB.continuousOn isCompact_Icc
  have hga := hg.mul_continuousOn hA.continuousOn isCompact_Icc
  have hgb := hg.mul_continuousOn hB.continuousOn isCompact_Icc
  have hi (x : ℝ) (hx : x ∈ unitI) :
      moment g A * (f x*B x) + moment f B * (g x*A x) ≤
      moment f A * (g x*B x) + moment g B * (f x*A x) := by
    unfold moment
    simp only [← integral_mul_const]
    rw [← integral_add (hga.mul_const _) (hfb.mul_const _),
        ← integral_add (hfa.mul_const _) (hgb.mul_const _)]
    apply setIntegral_mono_on ((hga.mul_const _).add (hfb.mul_const _))
      ((hfa.mul_const _).add (hgb.mul_const _)) measurableSet_Icc
    intro y hy
    simp only [Pi.add_apply]
    rcases le_total x y with h | h
    · linarith only [mul_nonneg (sub_nonneg.mpr (hfg x hx y hy h))
        (sub_nonneg.mpr (hAB x hx y hy h))]
    · linarith only [mul_nonneg (sub_nonneg.mpr (hfg y hy x hx h))
        (sub_nonneg.mpr (hAB y hy x hx h))]
  have hh := setIntegral_mono_on
    ((hfb.const_mul (moment g A)).add (hga.const_mul (moment f B)))
    ((hgb.const_mul (moment f A)).add (hfa.const_mul (moment g B))) measurableSet_Icc hi
  simp only [Pi.add_apply] at hh
  rw [integral_add (hfb.const_mul _) (hga.const_mul _),
    integral_add (hgb.const_mul _) (hfa.const_mul _)] at hh
  simp only [integral_const_mul, moment] at hh ⊢
  linarith only [hh]

theorem compare_monotone (hf : IntegrableOn f unitI) (hg : IntegrableOn g unitI)
    (hA : Continuous A)
    (hfg : ∀ x ∈ unitI, ∀ y ∈ unitI, x ≤ y → f x*g y ≤ f y*g x)
    (hm : MonotoneOn A unitI) :
    moment g A * (∫ w in unitI, f w) ≤ moment f A * (∫ w in unitI, g w) := by
  simpa [moment_const] using compare_ratio hf hg hA (continuous_const (y := (1:ℝ))) hfg
    (fun _ hx _ hy h => by simpa using hm hx hy h)

def nu (v q : ℝ) := moment (cone 3) (sq v) /
  moment (cone 3) (fun w => min (sq v w) q)

def tail (v a q : ℝ) := moment (cone 4) (fun w => delta a q (sq v w)) /
  (∫ w in unitI, cone 4 w)

theorem sq_mono (hv : 0 ≤ v) : MonotoneOn (sq v) unitI :=
  fun _ hx _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 h _) hv

theorem cone_pos (n : ℕ) : 0 < ∫ w in unitI, cone n w := by
  rw [unitI, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((show Continuous (cone n) by unfold cone; fun_prop).intervalIntegrable _ _)
    (fun _ hw => pow_pos (sub_pos.mpr hw.2) _) zero_lt_one

theorem trunc_pos (hv : 0 < v) (hq : 0 < q) :
    0 < moment (cone 3) (fun w => min (sq v w) q) := by
  rw [moment, unitI, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on _ _ zero_lt_one
  · apply Continuous.intervalIntegrable
    unfold cone sq
    fun_prop
  intro w hw
  exact mul_pos (pow_pos (sub_pos.mpr hw.2) _)
    (lt_min (mul_pos hv (pow_pos hw.1 _)) hq)

theorem one_le_nu (hv : 0 < v) (hq : 0 < q) : 1 ≤ nu v q := by
  rw [nu, le_div_iff₀ (trunc_pos hv hq), one_mul]
  exact moment_mono (cone_int 3) (fun _ hw => pow_nonneg (sub_nonneg.mpr hw.2) _)
    (by unfold sq; fun_prop) (by unfold sq; fun_prop) (fun _ _ => min_le_left _ _)

theorem first_law (hf : IntegrableOn f unitI) (hn : ∀ w ∈ unitI, 0 ≤ f w)
    (hfg : ∀ x ∈ unitI, ∀ y ∈ unitI, x ≤ y → f x*cone 3 y ≤ f y*cone 3 x)
    (hv : 0 < v) (hvV : v ≤ V) (hq : 0 < q) :
    nu v q * moment f (fun w => min (sq V w) q) ≤ moment f (sq V) := by
  have hcmp := compare_ratio hf (cone_int 3) (A := sq v)
    (B := fun w => min (sq v w) q) (by unfold sq; fun_prop)
    (by unfold sq; fun_prop) hfg (by
      intro x hx y hy h
      have hxy := sq_mono hv.le hx hy h
      have hn' : 0 ≤ sq v x := mul_nonneg hv.le (sq_nonneg _)
      rcases le_total (sq v y) q with hyq | hyq
      · rw [min_eq_left hyq, min_eq_left (hxy.trans hyq), mul_comm]
      rw [min_eq_right hyq]
      rcases le_total (sq v x) q with hxq | hxq
      · rw [min_eq_left hxq, mul_comm]
        exact mul_le_mul_of_nonneg_right hyq hn'
      rw [min_eq_right hxq]
      exact mul_le_mul_of_nonneg_right hxy hq.le)
  have h1 : nu v q * moment f (fun w => min (sq v w) q) ≤ moment f (sq v) := by
    rw [nu, div_mul_eq_mul_div, div_le_iff₀ (trunc_pos hv hq)]
    exact hcmp
  have h2 : moment f (fun w => min (sq V w) q) ≤
      V/v * moment f (fun w => min (sq v w) q) := by
    rw [← moment_mul]
    apply moment_mono hf hn (by unfold sq; fun_prop) (by unfold sq; fun_prop)
    intro w _
    rcases le_total (sq v w) q with h | h
    · rw [min_eq_left h, show V/v*sq v w = sq V w by unfold sq; field_simp]
      exact min_le_left _ _
    rw [min_eq_right h]
    exact (min_le_right _ _).trans (le_mul_of_one_le_left hq.le
      ((one_le_div hv).mpr hvV))
  have h3 : moment f (sq V) = V/v * moment f (sq v) := by
    rw [← moment_mul]
    congr 1
    ext w
    unfold sq
    field_simp
  rw [h3]
  apply le_trans (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans (one_le_nu hv hq)))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h1 (div_nonneg (hv.le.trans hvV) hv.le)

theorem second_law (hf : IntegrableOn f unitI) (hn : ∀ w ∈ unitI, 0 ≤ f w)
    (hfg : ∀ x ∈ unitI, ∀ y ∈ unitI, x ≤ y → f x*cone 4 y ≤ f y*cone 4 x)
    (hv : 0 < v) (hvV : v ≤ V) (ha : a < q) :
    tail v a q * (∫ w in unitI, f w) ≤ moment f (fun w => delta a q (sq V w)) := by
  have hcmp := compare_monotone hf (cone_int 4) (A := fun w => delta a q (sq v w))
    (by unfold delta call sq; fun_prop) hfg
    (fun _ hx _ hy h => delta_mono ha (sq_mono hv.le hx hy h))
  apply le_trans (b := moment f (fun w => delta a q (sq v w)))
  · rw [tail, div_mul_eq_mul_div, div_le_iff₀ (cone_pos 4)]
    exact hcmp
  exact moment_mono hf hn (by unfold delta call sq; fun_prop) (by unfold delta call sq; fun_prop)
    fun w _ => delta_mono ha (mul_le_mul_of_nonneg_right hvV (sq_nonneg w))

end Axis
end Segments
