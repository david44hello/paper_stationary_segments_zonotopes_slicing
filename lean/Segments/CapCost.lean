-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.CapMatch

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
namespace Cap

variable {h : ℕ} {Q : Set (Vec h)} {f : Vec h → ℝ} {c d D : ℝ}
  {φ ψ : ℝ → ℝ}

theorem expect_neg (h : ℕ) (c : ℝ) (g : ℝ → ℝ) :
    expect h c (fun a => -g a) = -expect h c g := by
  simp only [expect, neg_mul, intervalIntegral.integral_neg, mul_neg]
  ring

theorem convex_affine (hD : 0 ≤ D) (hc : ConvexOn ℝ (Ici d) ψ) :
    ConvexOn ℝ (Ici 0) (fun x => ψ (d + D * x)) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hsum
  have he := hc.2 (show d + D * x ∈ Ici d from le_add_of_nonneg_right (mul_nonneg hD hx))
    (show d + D * y ∈ Ici d from le_add_of_nonneg_right (mul_nonneg hD hy)) ha hb hsum
  simp only [smul_eq_mul] at he ⊢
  rw [show d + D * (a * x + b * y) = a * (d + D * x) + b * (d + D * y) by
    linear_combination -d * hsum]
  exact he

theorem deriv_affine (hD : 0 ≤ D) (hφ : ∀ x ∈ Ici d, HasDerivAt φ (ψ x) x)
    (a : ℝ) (ha : 0 ≤ a) :
    HasDerivAt (fun x => φ (d + D * x)) (D * ψ (d + D * a)) a := by
  have he := (hφ (d + D * a) (le_add_of_nonneg_right (mul_nonneg hD ha))).comp a
    (((hasDerivAt_id' a).const_mul D).const_add d)
  simpa only [Function.comp_def, mul_one, mul_comm (ψ _)] using he

/-- Equation (capmatch), for any nonnegative scale D. -/
theorem Matched.convex_deriv (H : Matched Q f c) (hD : 0 ≤ D)
    (hφ : ∀ x ∈ Ici d, HasDerivAt φ (ψ x) x) (hc : ConvexOn ℝ (Ici d) ψ) :
    expect h c (fun a => φ (d + D * a)) ≤ avg Q (fun x => φ (d + D * f x)) :=
  H.compare (k := fun x => D * ψ (d + D * x)) (fun a ha => deriv_affine hD hφ a ha.1)
    ((convex_affine hD hc).smul hD)

theorem Matched.concave_deriv (H : Matched Q f c) (hD : 0 ≤ D)
    (hφ : ∀ x ∈ Ici d, HasDerivAt φ (ψ x) x) (hc : ConcaveOn ℝ (Ici d) ψ) :
    avg Q (fun x => φ (d + D * f x)) ≤ expect h c (fun a => φ (d + D * a)) := by
  have he := H.convex_deriv hD (φ := fun x => -φ x) (ψ := fun x => -ψ x)
    (fun x hx => (hφ x hx).neg) hc.neg
  rw [expect_neg, avg, integral_neg, neg_div, neg_le_neg_iff] at he
  exact he

theorem hasDerivAt_inv_cost (hd : 0 < d) (x : ℝ) (hx : x ∈ Ici d) :
    HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ (-2 : ℤ))) x := by
  have hp : x ≠ 0 := (hd.trans_le hx).ne'
  simpa [one_div, neg_div] using! (hasDerivAt_id' x).inv hp

theorem concave_inv_deriv (hd : 0 < d) :
    ConcaveOn ℝ (Ici d) (fun x : ℝ => -(x ^ (-2 : ℤ))) :=
  ((convexOn_zpow (-2)).subset (Ici_subset_Ioi.mpr hd) (convex_Ici _)).neg

theorem Matched.reciprocal (H : Matched Q f c) (hd : 0 < d) (hD : 0 ≤ D) :
    avg Q (fun x => (d + D * f x)⁻¹) ≤ F h c d D (-1) := by
  simpa only [F, zpow_neg_one] using H.concave_deriv hD
    (hasDerivAt_inv_cost hd) (concave_inv_deriv hd)

theorem Matched.W_le (H : Matched Q f c) (hd : 0 < d) (hD : 0 ≤ D) :
    avg Q (fun x => 1 / (d + D * f x)) - 1 ≤ F h c d D (-1) - 1 := by
  simp only [one_div]
  exact sub_le_sub (H.reciprocal hd hD) le_rfl

theorem Matched.power (H : Matched Q f c) (hd : 0 ≤ d) (hD : 0 ≤ D) (i : ℕ) :
    F h c d D (i : ℤ) ≤ avg Q (fun x => (d + D * f x) ^ i) := by
  simp only [F, zpow_natCast]
  exact H.convex_deriv hD (ψ := fun x => (i : ℝ) * x ^ (i - 1))
    (fun x _ => hasDerivAt_pow i x)
    (((convexOn_pow (i - 1)).subset (Ici_subset_Ici.mpr hd)
      (convex_Ici _)).smul (Nat.cast_nonneg i))

theorem Matched.F2_le (H : Matched Q f c) (hd : 0 ≤ d) (hD : 0 ≤ D) :
    F h c d D 2 ≤ avg Q (fun x => (d + D * f x) ^ 2) := H.power hd hD 2

theorem Matched.F3_le (H : Matched Q f c) (hd : 0 ≤ d) (hD : 0 ≤ D) :
    F h c d D 3 ≤ avg Q (fun x => (d + D * f x) ^ 3) := H.power hd hD 3

theorem Matched.F5_le (H : Matched Q f c) (hd : 0 ≤ d) (hD : 0 ≤ D) :
    F h c d D 5 ≤ avg Q (fun x => (d + D * f x) ^ 5) := H.power hd hD 5

theorem expect_sub (h : ℕ) (c : ℝ) (hφ : Continuous φ) (hψ : Continuous ψ) :
    expect h c (fun a => φ a - ψ a) = expect h c φ - expect h c ψ := by
  simp only [expect, sub_mul, mul_sub]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

theorem deriv_cube_sub_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 3 - t ^ 2) (3 * x ^ 2 - 2 * x) x := by
  simpa using! (hasDerivAt_pow 3 x).sub (hasDerivAt_pow 2 x)

theorem Matched.F3_sub_F2_le (H : Matched Q f c) (hd : 0 ≤ d) (hD : 0 ≤ D) :
    F h c d D 3 - F h c d D 2 ≤
      avg Q (fun x => (d + D * f x) ^ 3 - (d + D * f x) ^ 2) := by
  have h1 : ConcaveOn ℝ (Ici d) (fun x : ℝ => x) := concaveOn_id (convex_Ici _)
  have h2 : ConvexOn ℝ (Ici d) (fun x : ℝ => x ^ 2) :=
    (convexOn_pow 2).subset (Ici_subset_Ici.mpr hd) (convex_Ici _)
  have he := H.convex_deriv hD (d := d) (φ := fun x => x ^ 3 - x ^ 2)
    (ψ := fun x => 3 * x ^ 2 - 2 * x) (fun x _ => deriv_cube_sub_sq x)
    ((h2.smul (by norm_num : (0 : ℝ) ≤ 3)).sub (h1.smul (by norm_num : (0 : ℝ) ≤ 2)))
  rw [expect_sub h c (φ := fun x => (d + D * x) ^ 3) (ψ := fun x => (d + D * x) ^ 2)
    (by fun_prop) (by fun_prop)] at he
  simpa [F] using he

end Cap
end Segments
