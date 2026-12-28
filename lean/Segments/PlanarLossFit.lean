-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PlanarLossDeficit
public import Segments.PlanarLossGain

@[expose] public section
noncomputable section
namespace Segments
namespace PlanarLoss

set_option autoImplicit false
open MeasureTheory Set

open PlanarVariance

variable {S : Set Plane} {R : Plane → ℝ} {N J : Mat 2} {u v : Plane}
    {j g j₀ g₀ F z : ℝ}

/-- The two sides of (threefit), with the *same* maximizing point and V.
The mixed-moment hypothesis states U[(1-R)Q] = F/2. -/
theorem threefit (hS : Body S) (hi : cov S = 1) (hR : Width S R) (hr : avg S R = 1)
    (hz : avg S (fun x => (R x-1)^2) = z)
    (h : Frame u v) (hu : N.mulVec u = b₁ j g • u) (hv : N.mulVec v = b₂ j g • v)
    (hpair : avg S (fun x => R x * quad N x) = N.trace - F/2)
    (hg : g^2 = 2*F - 5/2*j^2) (hF : F ≤ 2*z) (hz' : z ≤ 7/80)
    (hj₀ : 1/5 ≤ j₀) (hjj : j₀ ≤ j) (hj : j ≤ 8/25)
    (hg₀ : 1/4 ≤ g₀) (hgg : g₀ ≤ g) :
    ∃ p ∈ S, ∃ V ∈ Icc (3:ℝ) 6, quad N p = b₁ j g * V ∧
      (∀ x ∈ S, quad N x ≤ quad N p) ∧
      W₀ j₀ g₀ V ^ 3 / 165 ≤ avg S (errorSq N (5*j/4) R) ∧
      avg S (errorSq N (5*j/4) R) ≤ z - F/2 - g₀^2*(6-V)^2/60 := by
  have hg' : g ≤ 1/2 := by
    have hj2 : (1/5:ℝ)^2 ≤ j^2 :=
      pow_le_pow_left₀ (by norm_num) (hj₀.trans hjj) 2
    nlinarith only [hg, hF, hz', hj2]
  have ha : 0 ≤ b₂ j g := by unfold b₂; linarith
  have hab : b₂ j g ≤ b₁ j g := by unfold b₁ b₂; linarith
  have hb : 0 < b₁ j g := by unfold b₁; linarith
  obtain ⟨p,hp,V,hV,hQ,hmax,hvar⟩ := planar_deficit hS hi h hu hv ha hab hb
  have ht : N.trace = 5*j/4 := by rw [trace_eq h hu hv]; unfold b₁ b₂; ring
  have hq := (GammaDilation.mean hS hi N).trans ht
  refine ⟨p,hp,V,hV,hQ,hmax,radial_165 hS hR hp hQ hq hj₀ hjj hj hg₀ hgg hg' hV,?_⟩
  have ht2 : 2*(N*N).trace - 3/5*N.trace^2 = F/2 := by
    rw [trace_sq_eq h hu hv, ht]
    unfold b₁ b₂
    linarith only [hg]
  rw [ht2, show b₁ j g - b₂ j g = g/2 by unfold b₁ b₂; ring] at hvar
  have hg2 := pow_le_pow_left₀ (show 0 ≤ g₀ by linarith only [hg₀]) hgg 2
  rw [error_identity hS hR hr hq, hz, hpair, ht]
  linarith only [hvar, mul_le_mul_of_nonneg_right hg2 (sq_nonneg (6-V))]

/-- The optimal variance test on the whitened base. -/
def testMatrix (J : Mat 2) : Mat 2 := (1/2:ℝ) • (J + (3/4 * J.trace) • (1 : Mat 2))

def energy (J : Mat 2) : ℝ := (J*J).trace + 3/4 * J.trace^2

theorem test_pairing (J : Mat 2) : (testMatrix J * J).trace = energy J / 2 := by
  rw [testMatrix, Matrix.smul_mul, add_mul, Matrix.smul_mul, one_mul, Matrix.trace_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, energy]
  ring

private theorem eigen_test {t b : ℝ} (hu : J.mulVec u = t • u)
    (hb : (t+3/4*J.trace)/2 = b) : (testMatrix J).mulVec u = b • u := by
  rw [testMatrix, Matrix.smul_mulVec, Matrix.add_mulVec, hu, Matrix.smul_mulVec,
    Matrix.one_mulVec, ← add_smul, smul_smul, ← hb]
  congr 1
  ring

private theorem ordered_frame (hJ : J.IsSymm) :
    ∃ (u v : Plane) (x y : ℝ), Frame u v ∧ J.mulVec u = x • u ∧ J.mulVec v = y • v ∧ y ≤ x := by
  obtain ⟨u,v,x,y,h,hu,hv⟩ := exists_eigenframe hJ
  rcases le_total y x with hy | hx
  · exact ⟨u,v,x,y,h,hu,hv,hy⟩
  · exact ⟨v,u,y,x,swap h,hv,hu,hx⟩

/-- Section 7 on a whitened base. The only quadratic pairing required is
that for the single matrix (J + 3 tr(J) I / 4) / 2. The squared gap
hypothesis avoids choosing an order for eigenvalues in the application. -/
theorem normalized_gain_of_bound (hS : Body S) (hi : cov S = 1) (hR : Width S R)
    (hr : avg S R = 1) (hz : avg S (fun x => (R x-1)^2) = z)
    (hJ : J.IsSymm)
    (hpair : avg S (fun x => R x * quad (testMatrix J) x) =
      (testMatrix J).trace - (testMatrix J * J).trace)
    (hF : energy J ≤ 2*z) (hz' : z ≤ 7/80)
    (hj₀ : 1/5 ≤ j₀) (hjj : j₀ ≤ J.trace) (hj : J.trace ≤ 8/25)
    (hg₀ : 1/4 ≤ g₀) (hgg : g₀^2 ≤ 2*energy J - 5/2*J.trace^2) :
    gain j₀ g₀ ≤ 2*z - energy J := by
  obtain ⟨u,v,x,y,h,hu,hv,hxy⟩ := ordered_frame hJ
  have ht := trace_eq h hu hv
  have hg : (x-y)^2 = 2*energy J - 5/2*J.trace^2 := by
    rw [energy, trace_sq_eq h hu hv, ht]
    ring
  have hgg' : g₀ ≤ x-y := by nlinarith only [hg,hgg,hxy,hg₀]
  have h1 := eigen_test hu (b := b₁ J.trace (x-y)) (by rw [ht,b₁]; ring)
  have h2 := eigen_test hv (b := b₂ J.trace (x-y)) (by rw [ht,b₂]; ring)
  rw [test_pairing] at hpair
  obtain ⟨_,_,V,_,_,_,hl,hu'⟩ :=
    threefit hS hi hR hr hz h h1 h2 hpair hg hF hz' hj₀ hjj hj hg₀ hgg'
  exact (gain_le j₀ (by linarith only [hg₀] : 0 < g₀) V).trans (by linarith only [hl,hu'])

/-- On the normalized base even the preliminary F ≤ 2z follows from the
single quadratic pairing. This is useful when applying the estimate
directly in normalized coordinates. -/
theorem energy_bound (hS : Body S) (hi : cov S = 1) (hR : Width S R)
    (hr : avg S R = 1) (hz : avg S (fun x => (R x-1)^2) = z)
    (hJ : J.IsSymm)
    (hpair : avg S (fun x => R x * quad (testMatrix J) x) =
      (testMatrix J).trace - (testMatrix J * J).trace) : energy J ≤ 2*z := by
  let N := testMatrix J
  have hN : N.IsSymm := (hJ.add (Matrix.isSymm_one.smul _)).smul _
  have ht : N.trace = 5/4*J.trace := by
    simp only [N, testMatrix, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul]
    push_cast
    ring
  have hsq : 2*(N*N).trace - 3/5*N.trace^2 = energy J/2 := by
    conv_lhs => arg 1; arg 2; arg 1; rhs; unfold N testMatrix
    rw [Matrix.mul_smul, mul_add, Matrix.mul_smul, mul_one, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ht, show (N*J).trace = _ from test_pairing J]
    ring
  have hvar := (theorem_1_3 S hS hi N hN).1
  have hn : 0 ≤ avg S (errorSq N N.trace R) :=
    Chord.Stats.average_nonneg hS (fun _ _ => sq_nonneg _)
  rw [error_identity hS hR hr (GammaDilation.mean hS hi N), hz] at hn
  change avg S (fun x => R x * quad N x) = N.trace - (N * J).trace at hpair
  rw [hpair, show (N*J).trace = _ from test_pairing J] at hn
  linarith only [hvar,hsq,hn]

/-- Direct normalized application of (threegain). There are no a priori
variance, radial, or support estimates among the hypotheses. -/
theorem normalized_gain (hS : Body S) (hi : cov S = 1) (hR : Width S R)
    (hr : avg S R = 1) (hz : avg S (fun x => (R x-1)^2) = z)
    (hJ : J.IsSymm)
    (hpair : avg S (fun x => R x * quad (testMatrix J) x) =
      (testMatrix J).trace - (testMatrix J * J).trace)
    (hz' : z ≤ 7/80)
    (hj₀ : 1/5 ≤ j₀) (hjj : j₀ ≤ J.trace) (hj : J.trace ≤ 8/25)
    (hg₀ : 1/4 ≤ g₀) (hgg : g₀^2 ≤ 2*energy J - 5/2*J.trace^2) :
    gain j₀ g₀ ≤ 2*z - energy J :=
  normalized_gain_of_bound hS hi hR hr hz hJ hpair
    (energy_bound hS hi hR hr hz hJ hpair) hz' hj₀ hjj hj hg₀ hgg

end PlanarLoss
end Segments
