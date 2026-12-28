-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.AxisModel

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false
namespace Axis

/-! Exact moments of the quadratic density. Each truncated moment is a
polynomial integral up to its cut, including a cut at the support endpoint. -/

variable {k p r : ℝ}

theorem put_integral (k : ℝ) (hr : r ∈ unitI)
    (hp : r = 1 ∧ endpoint k ≤ p ∨ p = endpoint k * r^2) (i : ℕ) (hi : 0 < i) :
    model k (fun s => put p s ^ i) =
      ∫ w in Icc 0 r, pdf k w * (p - sq (endpoint k) w)^i := by
  let g := fun w => pdf k w * (p - sq (endpoint k) w)^i
  have hsub : Icc 0 r ⊆ unitI := Icc_subset_Icc le_rfl hr.2
  change _ = ∫ w in Icc 0 r, g w
  rw [← inter_eq_self_of_subset_right hsub, ← setIntegral_indicator measurableSet_Icc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro w hw
  change pdf k w * put p (sq (endpoint k) w)^i = (Icc 0 r).indicator g w
  by_cases h : w ∈ Icc 0 r
  · have hle : sq (endpoint k) w ≤ p := by
      apply (sq_mono (endpoint_pos k).le hw hr h.2).trans
      rcases hp with ⟨rfl,hk⟩ | he
      · simpa [sq] using hk
      exact he.ge
    rw [indicator_of_mem h,put,max_eq_left (sub_nonneg.mpr hle)]
  have hge : p ≤ sq (endpoint k) w := by
    rcases hp with ⟨rfl,hk⟩ | he
    · exact (h hw).elim
    rw [he]
    exact sq_mono (endpoint_pos k).le hr hw (le_of_not_ge fun h' => h ⟨hw.1,h'⟩)
  rw [indicator_of_notMem h,put,max_eq_right (sub_nonpos.mpr hge),zero_pow hi.ne',mul_zero]

def primitive₁ (k p r : ℝ) :=
  (p*(r - k*r^2 + k^2*r^3/3) -
   endpoint k*(r^3/3 - k*r^4/2 + k^2*r^5/5)) / mass k

def primitive₂ (k p r : ℝ) :=
  (p^2*(r - k*r^2 + k^2*r^3/3) -
   2*p*endpoint k*(r^3/3 - k*r^4/2 + k^2*r^5/5) +
   (endpoint k)^2*(r^5/5 - k*r^6/3 + k^2*r^7/7)) / mass k

theorem I₁_cut (hr : r ∈ unitI)
    (hp : r = 1 ∧ endpoint k ≤ p ∨ p = endpoint k * r^2) :
    I₁ k p = primitive₁ k p r := by
  have h := put_integral k hr hp 1 (by decide)
  simp only [pow_one] at h
  have he (w : ℝ) : pdf k w * (p-sq (endpoint k) w) =
      p*(pdf k w*w^0)-endpoint k*(pdf k w*w^2) := by unfold sq;ring
  have hi (f : ℝ → ℝ) (hf : Continuous f) : IntegrableOn f (Icc 0 r) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  simp_rw [he] at h
  rw [I₁,h,integral_sub (hi _ (by unfold pdf; fun_prop)) (hi _ (by unfold pdf; fun_prop)),
    integral_const_mul,integral_const_mul,int_pdf_pow k hr.1 0,int_pdf_pow k hr.1 2]
  unfold primitive₁
  push_cast
  ring

theorem I₂_cut (hr : r ∈ unitI)
    (hp : r = 1 ∧ endpoint k ≤ p ∨ p = endpoint k * r^2) :
    I₂ k p = primitive₂ k p r := by
  have he (w : ℝ) : pdf k w * (p-sq (endpoint k) w)^2 =
      p^2*(pdf k w*w^0)-2*p*endpoint k*(pdf k w*w^2)+(endpoint k)^2*(pdf k w*w^4) := by
    unfold sq
    ring
  have hi (f : ℝ → ℝ) (hf : Continuous f) : IntegrableOn f (Icc 0 r) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  rw [I₂,put_integral k hr hp 2 (by decide)]
  simp_rw [he]
  rw [integral_add (hi _ (by unfold pdf; fun_prop)) (hi _ (by unfold pdf; fun_prop)),
    integral_sub (hi _ (by unfold pdf; fun_prop)) (hi _ (by unfold pdf; fun_prop)),
    integral_const_mul,integral_const_mul,integral_const_mul,int_pdf_pow k hr.1 0,
    int_pdf_pow k hr.1 2,int_pdf_pow k hr.1 4]
  unfold primitive₂
  push_cast
  ring

theorem I₁_small (k : ℝ) (hr : r ∈ unitI) :
    I₁ k (endpoint k*r^2) =
      r*(endpoint k*r^2)/mass k*(2/3-k*r/2+2*k^2*r^2/15) := by
  rw [I₁_cut hr (.inr rfl),primitive₁]
  ring

theorem I₂_small (k : ℝ) (hr : r ∈ unitI) :
    I₂ k (endpoint k*r^2) =
      r*(endpoint k*r^2)^2/mass k*(8/15-k*r/3+8*k^2*r^2/105) := by
  rw [I₂_cut hr (.inr rfl),primitive₂]
  ring

theorem I₁_large (hp : endpoint k ≤ p) : I₁ k p = p-1 := by
  rw [I₁_cut (show (1:ℝ) ∈ unitI by norm_num [unitI]) (.inl ⟨rfl,hp⟩), primitive₁]
  have he := pdf_normalized k
  rw [pdf_second] at he
  have hm := mass_pos k
  rw [← mul_div_assoc, div_eq_iff hm.ne'] at he
  rw [div_eq_iff hm.ne']
  unfold mass second at *
  linarith only [he]

theorem I₂_large (hp : endpoint k ≤ p) :
    I₂ k p = p^2-2*p+(endpoint k)^2*(1/5-k/3+k^2/7)/mass k := by
  rw [I₂_cut (show (1:ℝ) ∈ unitI by norm_num [unitI]) (.inl ⟨rfl,hp⟩),primitive₂]
  have he := pdf_normalized k
  rw [pdf_second] at he
  have hm := mass_pos k
  rw [← mul_div_assoc, div_eq_iff hm.ne'] at he
  rw [div_eq_iff hm.ne', add_mul,div_mul_cancel₀ _ hm.ne']
  unfold mass second at *
  linarith only [congrArg (fun x => p*x) he]

theorem I₁_pos (hk : k ∈ unitI) (hr : r ∈ unitI) (hr' : 0 < r) :
    0 < I₁ k (endpoint k*r^2) := by
  rw [I₁_small k hr]
  apply mul_pos (div_pos (mul_pos hr' (mul_pos (endpoint_pos k)
    (pow_pos hr' _))) (mass_pos _))
  have hl : k*r ≤ 1 := (mul_le_of_le_one_right hk.1 hr.2).trans hk.2
  nlinarith [sq_nonneg (k*r)]

end Axis
end Segments
