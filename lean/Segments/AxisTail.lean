-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.AxisModel

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false
namespace Axis

/-! Truncated cone moments for the two weighted laws. -/

variable {v r q a : ℝ}

theorem cone_mass (n : ℕ) : (∫ w in unitI, cone n w) = 1/((n:ℝ)+1) := by
  rw [unitI,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  unfold cone
  rw [intervalIntegral.integral_comp_sub_left (fun w => w^n) 1,sub_self,sub_zero,
    integral_pow]
  simp

theorem cone_call (n : ℕ) (hv : 0 < v) (hr : r ∈ unitI) :
    moment (cone n) (fun w => call (v*r^2) (sq v w)) =
      v*((1-r^2)*((1-r)^(n+1)/((n:ℝ)+1)) -
        2*((1-r)^(n+1+1)/((n:ℝ)+2)) + (1-r)^(n+2+1)/((n:ℝ)+3)) := by
  let g := fun w => cone n w * (sq v w-v*r^2)
  have hsub : Icc r 1 ⊆ unitI := Icc_subset_Icc hr.1 le_rfl
  have he : moment (cone n) (fun w => call (v*r^2) (sq v w)) = ∫ w in Icc r 1, g w := by
    rw [← inter_eq_self_of_subset_right hsub, ← setIntegral_indicator measurableSet_Icc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro w hw
    change cone n w * call (v*r^2) (sq v w) = (Icc r 1).indicator g w
    rcases le_total r w with h | h
    · have hle : v*r^2 ≤ sq v w := sq_mono hv.le hr hw h
      simp only [indicator_of_mem (show w ∈ Icc r 1 from ⟨h,hw.2⟩),call,
        max_eq_left (sub_nonneg.mpr hle),g]
    have hge : sq v w ≤ v*r^2 := sq_mono hv.le hw hr h
    rcases h.eq_or_lt with rfl | h
    · rw [indicator_of_mem (show w ∈ Icc w 1 from ⟨le_rfl,hw.2⟩)]
      simp [call,sq,g]
    rw [indicator_of_notMem (show w ∉ Icc r 1 from fun hh => h.not_ge hh.1),
      call,max_eq_right (sub_nonpos.mpr hge),mul_zero]
  let F := fun w : ℝ => v*((1-r^2)*w^n - 2*w^(n+1)+w^(n+2))
  have hid : g = fun w => F (1-w) := by
    ext w
    unfold g cone sq F
    rw [pow_add,pow_add];ring
  rw [he,hid,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hr.2,
    intervalIntegral.integral_comp_sub_left F 1,sub_self,
    intervalIntegral.integral_of_le (sub_nonneg.mpr hr.2),← integral_Icc_eq_integral_Ioc]
  have hi (f : ℝ → ℝ) (hf : Continuous f) : IntegrableOn f (Icc 0 (1-r)) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  unfold F
  rw [integral_const_mul,integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    integral_sub (hi _ (by fun_prop)) (hi _ (by fun_prop)),integral_const_mul,integral_const_mul,
    int_pow (sub_nonneg.mpr hr.2),int_pow (sub_nonneg.mpr hr.2),int_pow (sub_nonneg.mpr hr.2)]
  push_cast
  ring

def capFactor (r : ℝ) := (1-r)^5*(1+5*r)
def capTail (v r : ℝ) := v*(1-r)^6*(1+6*r)/21

theorem call_three (hv : 0 < v) (hr : r ∈ unitI) :
    moment (cone 3) (fun w => call (v*r^2) (sq v w)) = v/60*capFactor r := by
  rw [cone_call _ hv hr,capFactor]
  push_cast
  ring

theorem call_four (hv : 0 < v) (hr : r ∈ unitI) :
    moment (cone 4) (fun w => call (v*r^2) (sq v w)) /
      (∫ x in unitI, cone 4 x) = capTail v r := by
  rw [cone_call _ hv hr,cone_mass,capTail]
  push_cast
  ring

theorem cone_three_second (hv : 0 < v) : moment (cone 3) (sq v) = v/60 := by
  have he (w : ℝ) : call (v*0^2) (sq v w) = sq v w := by
    simp [call,max_eq_left (show 0 ≤ sq v w from mul_nonneg hv.le (sq_nonneg _))]
  have h := call_three hv (show (0:ℝ) ∈ unitI by norm_num [unitI])
  simp only [he] at h
  simpa [capFactor] using h

theorem nu_formula (hv : 0 < v) (hr : r ∈ unitI) :
    nu v (v*r^2) = 1/(1-capFactor r) := by
  have he (w : ℝ) : min (sq v w) (v*r^2) = sq v w - call (v*r^2) (sq v w) := by
    unfold call
    rcases le_total (sq v w) (v*r^2) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h),sub_zero]
    rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
    ring
  have ht : moment (cone 3) (fun w => min (sq v w) (v*r^2)) =
      moment (cone 3) (sq v) - moment (cone 3) (fun w => call (v*r^2) (sq v w)) := by
    simp only [he,moment,mul_sub]
    rw [integral_sub]
    all_goals apply ContinuousOn.integrableOn_compact isCompact_Icc
    · unfold cone sq
      fun_prop
    · unfold cone call sq
      fun_prop
  rw [nu,ht,cone_three_second hv,call_three hv hr,← mul_one_sub (v/60)]
  simpa only [mul_one] using mul_div_mul_left (1:ℝ) (1-capFactor r)
    (show v/60 ≠ 0 by positivity)

theorem tail_formula (v a q : ℝ) : tail v a q =
    (moment (cone 4) (fun w => call a (sq v w)) / (∫ w in unitI, cone 4 w) -
     moment (cone 4) (fun w => call q (sq v w)) / (∫ w in unitI, cone 4 w)) / (q-a) := by
  simp only [tail,delta,moment,← mul_div_assoc,mul_sub]
  rw [integral_div,integral_sub,div_right_comm,sub_div]
  all_goals apply ContinuousOn.integrableOn_compact isCompact_Icc
  all_goals unfold cone call sq; fun_prop

theorem tail_bounds (v : ℝ) (ha : a < q) : tail v a q ∈ unitI := by
  have hc : Continuous (fun w => delta a q (sq v w)) := by unfold delta call sq; fun_prop
  have hnn : ∀ w ∈ unitI, 0 ≤ cone 4 w :=
    fun _ hw => pow_nonneg (sub_nonneg.mpr hw.2) _
  have hd (s : ℝ) : delta a q s ∈ unitI := by
    constructor
    · rcases le_total s a with h|h
      · exact (delta_low h ha).ge
      rw [← delta_low le_rfl ha]
      exact delta_mono ha h
    rcases le_total s q with h|h
    · rw [← delta_high le_rfl ha]
      exact delta_mono ha h
    exact (delta_high h ha).le
  constructor
  · apply div_nonneg _ (cone_pos 4).le
    exact setIntegral_nonneg measurableSet_Icc fun w hw => mul_nonneg (hnn w hw) (hd _).1
  rw [tail,div_le_one (cone_pos 4)]
  simpa only [moment_const,mul_one] using moment_mono (cone_int 4) hnn hc
    (continuous_const (y := (1:ℝ))) (fun _ _ => (hd _).2)

end Axis
end Segments
