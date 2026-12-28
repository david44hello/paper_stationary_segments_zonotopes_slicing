-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.AxisLaw

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false
namespace Axis

/-! Secant comparison without regularity assumptions at the endpoints. -/

variable {f g ψ : ℝ → ℝ} {u v V : ℝ}

/-- The gap above the secant has the same sign as (x-u)(x-v). -/
theorem secant_sign (hc : ConvexOn ℝ univ ψ) (huv : u < v) :
    ∃ c d : ℝ, (∀ x ∈ Icc u v, ψ x ≤ c*x+d) ∧
      (∀ x, x ≤ u ∨ v ≤ x → c*x+d ≤ ψ x) := by
  let c := (ψ v-ψ u)/(v-u)
  refine ⟨c, ψ u-c*u, ?_, ?_⟩
  · intro x hx
    rcases hx.1.eq_or_lt with h | h
    · rw [← h]; linarith
    have h1 := hc.secant_mono (mem_univ u) (mem_univ x) (mem_univ v) h.ne' huv.ne' hx.2
    change (ψ x-ψ u)/(x-u) ≤ c at h1
    linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp h1]
  intro x hx
  rcases hx with h | h
  · rcases h.eq_or_lt with rfl | h
    · linarith
    have h1 := hc.slope_mono_adjacent (mem_univ x) (mem_univ v) h huv
    change (ψ u-ψ x)/(u-x) ≤ c at h1
    linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp h1]
  have h1 := hc.secant_mono (mem_univ u) (mem_univ v) (mem_univ x) huv.ne'
    (huv.trans_le h).ne' h
  change c ≤ (ψ x-ψ u)/(x-u) at h1
  linarith only [(le_div_iff₀ (sub_pos.mpr (huv.trans_le h))).mp h1]

theorem moment_affine_sub (hf : IntegrableOn f unitI) (hψ : Continuous ψ) (V c d : ℝ) :
    moment f (fun w => ψ (sq V w) - (c*sq V w+d)) =
      moment f (fun w => ψ (sq V w)) - (c*moment f (sq V)+(∫ w in unitI, f w)*d) := by
  rw [← moment_mul, ← moment_const]
  have hi {A : ℝ → ℝ} (ha : Continuous A) :=
    hf.mul_continuousOn ha.continuousOn isCompact_Icc
  simp only [moment, mul_sub, mul_add]
  rw [integral_sub, integral_add]
  · exact hi (by unfold sq; fun_prop)
  · exact hi continuous_const
  · exact hi (by unfold sq; fun_prop)
  · exact (hi (A := fun w => c * sq V w) (by unfold sq; fun_prop)).add (hi continuous_const)

theorem crossing (hf : IntegrableOn f unitI) (hg : IntegrableOn g unitI)
    (h0 : (∫ w in unitI, f w) = ∫ w in unitI, g w)
    (h2 : moment f (sq V) = moment g (sq V)) (hV : 0 < V)
    (hcross : ∀ x ∈ unitI, ∀ y ∈ unitI, g x < f x → g y < f y →
      ∀ z ∈ Ioo x y, g z ≤ f z)
    (hψ : Continuous ψ) (hc : ConvexOn ℝ univ ψ) (hn : ∀ x, 0 ≤ ψ x) :
    moment f (fun w => ψ (sq V w)) ≤ moment g (fun w => ψ (sq V w)) := by
  let S := {w ∈ unitI | g w < f w}
  by_cases ht : ∃ x ∈ S, ∃ y ∈ S, x < y
  · obtain ⟨x, hx, y, hy, hxy⟩ := ht
    have hb : BddBelow S := ⟨0, fun _ h => h.1.1⟩
    have ha : BddAbove S := ⟨1, fun _ h => h.1.2⟩
    have hne : S.Nonempty := ⟨x,hx⟩
    have hu : sInf S ∈ unitI :=
      ⟨le_csInf hne (fun _ h => h.1.1), (csInf_le hb hx).trans hx.1.2⟩
    have hv : sSup S ∈ unitI :=
      ⟨hy.1.1.trans (le_csSup ha hy), csSup_le hne (fun _ h => h.1.2)⟩
    have huv := (csInf_le hb hx).trans_lt (hxy.trans_le (le_csSup ha hy))
    have huv' : sq V (sInf S) < sq V (sSup S) :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ huv hu.1 (by decide)) hV
    obtain ⟨c,d,hi,ho⟩ := secant_sign hc huv'
    let A := fun w => ψ (sq V w) - (c*sq V w+d)
    have hA : Continuous A := by unfold A sq; fun_prop
    have hh : moment f A ≤ moment g A := by
      apply setIntegral_mono_on (hf.mul_continuousOn hA.continuousOn isCompact_Icc)
        (hg.mul_continuousOn hA.continuousOn isCompact_Icc) measurableSet_Icc
      intro w hw
      rcases lt_or_ge (g w) (f w) with h | h
      · have hwS : w ∈ S := ⟨hw,h⟩
        exact mul_le_mul_of_nonpos_right h.le (sub_nonpos.mpr (hi _
          ⟨sq_mono hV.le hu hw (csInf_le hb hwS), sq_mono hV.le hw hv (le_csSup ha hwS)⟩))
      rcases lt_or_ge (sInf S) w with h1 | h1
      · rcases lt_or_ge w (sSup S) with h2' | h2'
        · obtain ⟨l, hl, hlw⟩ := exists_lt_of_csInf_lt hne h1
          obtain ⟨r, hr, hwr⟩ := exists_lt_of_lt_csSup hne h2'
          exact le_of_eq (congrArg (fun t => t * A w)
            (h.antisymm (hcross l hl.1 r hr.1 hl.2 hr.2 w ⟨hlw,hwr⟩)))
        exact mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (ho _
          (.inr (sq_mono hV.le hv hw h2'))))
      exact mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (ho _
        (.inl (sq_mono hV.le hw hu h1))))
    unfold A at hh
    rw [moment_affine_sub hf hψ, moment_affine_sub hg hψ, h0, h2] at hh
    exact (sub_le_sub_iff_right _).mp hh
  have hs : S.Subsingleton := by
    intro x hx y hy
    exact le_antisymm (le_of_not_gt fun h => ht ⟨y,hy,x,hx,h⟩)
      (le_of_not_gt fun h => ht ⟨x,hx,y,hy,h⟩)
  have hnull : ∀ᵐ w ∂volume.restrict unitI, w ∉ S := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hs.measure_zero (volume.restrict unitI)
  have hA : Continuous (fun w => ψ (sq V w)) := by unfold sq; fun_prop
  apply integral_mono_ae (hf.mul_continuousOn hA.continuousOn isCompact_Icc)
    (hg.mul_continuousOn hA.continuousOn isCompact_Icc)
  filter_upwards [hnull, ae_restrict_mem measurableSet_Icc] with w hw hw'
  exact mul_le_mul_of_nonneg_right (le_of_not_gt fun h => hw ⟨hw', h⟩) (hn _)

/-- A concave square root on the supported interval crosses an affine square root
in the order required by the secant comparison. -/
theorem root_crossing {t k c : ℝ} (hk : k ∈ unitI) (hc : 0 < c)
    (hfn : ∀ x ∈ unitI, 0 ≤ f x)
    (hroot : ConcaveOn ℝ (Icc 0 t) (fun w => Real.sqrt (f w)))
    (hz : ∀ x ∈ unitI, t < x → f x = 0)
    (x : ℝ) (hx : x ∈ unitI) (y : ℝ) (hy : y ∈ unitI)
    (h1 : (1-k*x)^2/c < f x) (h2 : (1-k*y)^2/c < f y)
    (z : ℝ) (hz' : z ∈ Ioo x y) : (1-k*z)^2/c ≤ f z := by
  have hmem (w : ℝ) (hw : w ∈ unitI) (hh : (1-k*w)^2/c < f w) : w ∈ Icc 0 t := by
    refine ⟨hw.1, le_of_not_gt fun h => ?_⟩
    rw [hz w hw h] at hh
    exact (not_lt_of_ge (by positivity)) hh
  have hc' := Real.sqrt_pos.2 hc
  have hsq (w : ℝ) : ((1-k*w)/Real.sqrt c)^2 = (1-k*w)^2/c := by
    rw [div_pow, Real.sq_sqrt hc.le]
  have hle (w : ℝ) (hw : w ∈ unitI) (hh : (1-k*w)^2/c < f w) :
      (1-k*w)/Real.sqrt c ≤ Real.sqrt (f w) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [hsq, Real.sq_sqrt (hfn w hw)]
    exact hh.le
  have hzI : z ∈ unitI := ⟨hx.1.trans hz'.1.le, hz'.2.le.trans hy.2⟩
  have hn : 0 ≤ (1-k*z)/Real.sqrt c := div_nonneg (sub_nonneg.mpr
    ((mul_le_of_le_one_right hk.1 hzI.2).trans hk.2)) hc'.le
  rw [← hsq, ← Real.sq_sqrt (hfn z hzI)]
  apply pow_le_pow_left₀ hn
  have h := hroot.slope_anti_adjacent (hmem x hx h1) (hmem y hy h2) hz'.1 hz'.2
  have h' := (div_le_div_iff₀ (sub_pos.mpr hz'.2) (sub_pos.mpr hz'.1)).mp h
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (hz'.1.trans hz'.2))
  simp only [div_eq_mul_inv] at hle ⊢
  linarith only [h', mul_le_mul_of_nonneg_right (hle x hx h1) (sub_nonneg.mpr hz'.2.le),
    mul_le_mul_of_nonneg_right (hle y hy h2) (sub_nonneg.mpr hz'.1.le)]

end Axis
end Segments
