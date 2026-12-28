-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

variable {n : ℕ} {K : Set (Vec n)}

theorem Body.vol_pos (hK : Body K) : 0 < volume.real K :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hK.full).ne'
    hK.compact.measure_lt_top.ne

theorem Body.linear_image (hK : Body K) (A : Vec n ≃ₗ[ℝ] Vec n) :
    Body (A '' K) where
  compact := hK.compact.image A.toContinuousLinearEquiv.continuous
  convex := hK.convex.linear_image (A : Vec n →ₗ[ℝ] Vec n)
  symm y := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, (hK.symm x).mp hx, map_neg A x⟩
    · rintro ⟨x, hx, hxy⟩
      refine ⟨-x, (hK.symm x).mp hx, ?_⟩
      rw [map_neg, hxy, neg_neg]
  full := by
    let h := A.toContinuousLinearEquiv.toHomeomorph
    have he : (h : Vec n → Vec n) = A := rfl
    rw [← he, ← h.image_interior K]
    exact hK.full.image h

/-- The two Jacobian factors cancel in a uniform average. -/
theorem avg_image (A : Vec n ≃ₗ[ℝ] Vec n) (K : Set (Vec n))
    (f : Vec n → ℝ) : avg (A '' K) f = avg K (fun x => f (A x)) := by
  let e : Vec n ≃ᵐ Vec n := A.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : (e : Vec n → Vec n) = (A : Vec n →ₗ[ℝ] Vec n) := rfl
  have hdet : (A : Vec n →ₗ[ℝ] Vec n).det ≠ 0 := A.isUnit_det'.ne_zero
  have hpre : e ⁻¹' (A '' K) = K := A.injective.preimage_image K
  have hm := setIntegral_map_equiv (μ := volume) e f (A '' K)
  rw [hpre, he, Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet,
    Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    smul_eq_mul, abs_inv] at hm
  have hvol : volume.real (A '' K) =
      |(A : Vec n →ₗ[ℝ] Vec n).det| * volume.real K := by
    have := Measure.addHaar_image_linearMap (volume : Measure (Vec n))
      (A : Vec n →ₗ[ℝ] Vec n) K
    change volume (A '' K) = _ at this
    simp only [Measure.real, this, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  unfold avg
  rw [hvol, div_mul_eq_div_div, div_eq_inv_mul (∫ x in A '' K, f x), hm]
  rfl

theorem cube_body (n : ℕ) : Body (cube n) where
  compact := isCompact_Icc
  convex := convex_Icc _ _
  symm x := by
    simp only [cube, mem_Icc, Pi.le_def, Pi.neg_apply]
    constructor
    · exact fun h => ⟨fun i => neg_le_neg (h.2 i), fun i => neg_le.mp (h.1 i)⟩
    · exact fun h => ⟨fun i => neg_le.mp (h.2 i), fun i => neg_le_neg_iff.mp (h.1 i)⟩
  full := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    apply Filter.mem_of_superset (Metric.ball_mem_nhds (0 : Vec n) one_pos)
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have bound (i : Fin n) : |x i| < 1 := by
      rw [← Real.norm_eq_abs]
      exact lt_of_le_of_lt (norm_le_pi_norm x i) hx
    exact ⟨fun i => (abs_lt.mp (bound i)).1.le, fun i => (abs_lt.mp (bound i)).2.le⟩

theorem cube_two_integral (i j : ℕ) :
    (∫ x in cube 2, x 0 ^ i * x 1 ^ j) =
    ((1 - (-1 : ℝ) ^ (i+1)) / (i+1 : ℝ)) * ((1 - (-1 : ℝ) ^ (j+1)) / (j+1 : ℝ)) := by
  let s := Icc (-1 : ℝ) 1
  let e : Plane ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hs : cube 2 = e ⁻¹' (s ×ˢ s) := by
    ext x
    change ((_ ≤ x ∧ x ≤ _) ↔ (x 0 ∈ s ∧ x 1 ∈ s))
    simp only [Pi.le_def, Fin.forall_fin_two, s, mem_Icc]
    tauto
  have hpow (m : ℕ) : (∫ t in s, t^m) = (1 - (-1 : ℝ) ^ (m+1)) / (m+1 : ℝ) := by
    unfold s
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
       integral_pow, one_pow]
  rw [hs]
  have h := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb e.measurableEmbedding
    (fun y : ℝ × ℝ => y.1 ^ i * y.2 ^ j) (s ×ˢ s)
  refine h.trans ?_
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun t : ℝ => t^i) (fun t : ℝ => t^j),
    hpow, hpow]

theorem cube_two_area : volume.real (cube 2) = 4 := by
  have h := cube_two_integral 0 0
  norm_num [setIntegral_const] at h
  exact h

theorem cube_two_avg (i j : ℕ) : avg (cube 2) (fun x => x 0 ^ i * x 1 ^ j) =
    ((1 - (-1 : ℝ) ^ (i+1)) / (i+1 : ℝ)) * ((1 - (-1 : ℝ) ^ (j+1)) / (j+1 : ℝ)) / 4 := by
  rw [avg, cube_two_integral, cube_two_area]

end Segments
