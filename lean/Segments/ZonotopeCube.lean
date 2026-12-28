-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs
public import Segments.ZonotopeAffine

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
namespace Segments

namespace Zono
variable {n : ℕ}

private theorem cube_integral (f : Fin n → ℝ → ℝ) :
    (∫ x in cube n, ∏ i, f i (x i)) =
      ∏ i, ∫ t in Icc (-1 : ℝ) 1, f i t := by
  rw [cube, ← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod _

theorem volume_cube (n : ℕ) : volume.real (cube n) = 2 ^ n := by
  have h := cube_integral (n := n) (fun _ _ => 1)
  norm_num [Real.volume_real_Icc] at h
  exact h

theorem one_moment : (∫ t in Icc (-1 : ℝ) 1, t) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_id]
  norm_num

theorem two_moment : (∫ t in Icc (-1 : ℝ) 1, t * t) = 2/3 := by
  simp_rw [← sq]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_pow]
  norm_num

theorem cov_cube (n : ℕ) : cov (cube n) = (1/3 : ℝ) • (1 : Mat n) := by
  ext i j
  let f := fun k : Fin n => fun t : ℝ => (if k = i then t else 1) * (if k = j then t else 1)
  have h (x : Vec n) : x i * x j = ∏ k, f k (x k) := by
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [cov, Matrix.of_apply, avg, h, cube_integral, volume_cube,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    have h' (k : Fin n) : (∫ t in Icc (-1 : ℝ) 1, f k t) =
        2 * (if k = i then (1/3 : ℝ) else 1) := by
      by_cases hk : k = i
      · norm_num [f, hk, two_moment]
      · norm_num [f, hk, Real.volume_real_Icc]
    simp only [h', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_div_cancel_left₀ _ (by positivity : (2 : ℝ)^n ≠ 0)]
    simp
  · have hi : (∫ t in Icc (-1 : ℝ) 1, f i t) = 0 := by simpa [f, hij] using one_moment
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
    simp [hij]

theorem iso_cube (n : ℕ) : iso (cube n) = 1 := by
  rw [iso, cov_cube, Matrix.det_smul, Matrix.det_one, Fintype.card_fin,
    mul_one, volume_cube, ← mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

theorem iso_para {K : Set (Vec n)} (hK : Parallelepiped K) : iso K = 1 := by
  obtain ⟨A, rfl⟩ := hK
  rw [iso_linear A (show IsCompact (cube n) from isCompact_Icc), iso_cube]

theorem dim_one {m : ℕ} {a : Fin m → Vec 1} (ha : Submodule.span ℝ (range a) = ⊤) :
    Parallelepiped (zonotope a) := by
  obtain ⟨v, hv, hm⟩ := (compact a).exists_isMaxOn
    ((full ha).mono interior_subset) (continuous_apply 0).continuousOn
  have hmin (x : Vec 1) (hx : x ∈ zonotope a) : -(x 0) ≤ v 0 :=
    hm ((symm a x).mp hx)
  have hp : 0 < v 0 := by
    by_contra! hn
    have sub : zonotope a ⊆ {0} := by
      intro x hx
      have hx' : x 0 ≤ v 0 := hm hx
      change x = 0
      ext i
      rw [Subsingleton.elim i 0, Pi.zero_apply]
      linarith [hmin x hx]
    have hz := measure_mono (μ := volume) sub
    rw [measure_singleton] at hz
    exact (vol_pos ha).ne' (by rw [Measure.real_def, nonpos_iff_eq_zero.mp hz, ENNReal.toReal_zero])
  let A := LinearEquiv.smulOfUnit (M := Vec 1) (Units.mk0 (v 0) hp.ne')
  refine ⟨A, ?_⟩
  ext x
  constructor
  · intro hx
    have hx' : x 0 ≤ v 0 := hm hx
    refine ⟨fun _ => x 0 / v 0, mem_cube.mpr (fun i => ?_), ?_⟩
    · exact ⟨(le_div_iff₀ hp).mpr (by linarith [hmin x hx]),
        (div_le_iff₀ hp).mpr (by linarith)⟩
    · ext i
      change v 0 * (x 0 / v 0) = x i
      rw [Subsingleton.elim i 0, mul_div_cancel₀ _ hp.ne']
  · rintro ⟨c, hc, rfl⟩
    have hc' := mem_cube.mp hc 0
    have hm' := (convex a) hv ((symm a v).mp hv)
      (show 0 ≤ (1 + c 0)/2 by linarith [hc'.1])
      (show 0 ≤ (1 - c 0)/2 by linarith [hc'.2]) (by ring)
    convert hm' using 1
    ext i
    change v 0 * c i = (1 + c 0)/2 * v i + (1 - c 0)/2 * (-v i)
    rw [Subsingleton.elim i 0]
    ring

end Zono

end Segments
