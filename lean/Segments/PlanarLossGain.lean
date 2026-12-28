-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PlanarLossRay
public import Segments.ChordStats

@[expose] public section
noncomputable section
namespace Segments
namespace PlanarLoss

set_option autoImplicit false
open MeasureTheory Set

/-! Exact constants for the Section 7 loss inequality and the tangent at 28/5. -/

def b₁ (j g : ℝ) : ℝ := 5*j/8 + g/4
def b₂ (j g : ℝ) : ℝ := 5*j/8 - g/4
def W₀ (j₀ g₀ V : ℝ) : ℝ := 5/3 * max (b₁ j₀ g₀ * V - 5*j₀/4 - 2/3) 0
def p₀ (j₀ g₀ : ℝ) : ℝ := 5*b₁ j₀ g₀ * W₀ j₀ g₀ (28/5)^2 / 165
def gain (j₀ g₀ : ℝ) : ℝ :=
  2*(W₀ j₀ g₀ (28/5)^3/165 + 2*p₀ j₀ g₀/5 - 15*(p₀ j₀ g₀)^2/g₀^2)

variable {j g j₀ g₀ V : ℝ} {S : Set Plane} {R : Plane → ℝ} {N : Mat 2} {p : Plane}

theorem W₀_nonneg (j₀ g₀ V : ℝ) : 0 ≤ W₀ j₀ g₀ V :=
  mul_nonneg (by norm_num) (le_max_right _ _)

private theorem parameter_bound (hj : j ≤ 8/25) (hg : g ≤ 1/2) (hV : V ∈ Icc (3:ℝ) 6) :
    b₁ j g * V ≤ 39/20 := by
  have hb : b₁ j g ≤ 13/40 := by unfold b₁; linarith only [hj,hg]
  linarith only [mul_le_mul_of_nonneg_right hb (by linarith [hV.1] : 0 ≤ V), hV.2]

private theorem W₀_upper (hj₀ : 1/5 ≤ j₀) (hj : j₀ ≤ 8/25) (hg : g₀ ≤ 1/2)
    (hV : V ∈ Icc (3:ℝ) 6) : W₀ j₀ g₀ V ≤ 11/5 := by
  unfold W₀
  have : max (b₁ j₀ g₀ * V - 5*j₀/4 - 2/3) 0 ≤ 33/25 :=
    max_le (by linarith only [parameter_bound hj hg hV,hj₀]) (by norm_num)
  linarith only [this]

private theorem intercept (hjj : j₀ ≤ j) (hgg : g₀ ≤ g) (hV : 3 ≤ V)
    (hpos : 0 < W₀ j₀ g₀ V) :
    2/3 + 5*j/4 - b₁ j g * V ≤ -3 * W₀ j₀ g₀ V / 5 := by
  have h : 0 < b₁ j₀ g₀ * V - 5*j₀/4 - 2/3 := by
    by_contra! h
    rw [W₀, max_eq_right h, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [W₀, max_eq_left h.le]
  unfold b₁
  linarith only [mul_nonneg (sub_nonneg.mpr hjj) (show 0 ≤ V-2 by linarith),
    mul_nonneg (sub_nonneg.mpr hgg) (show 0 ≤ V by linarith)]

/-- The exact 1/165 estimate. No angular hypotheses or integrability
assumptions are needed in addition to the geometry of the base and width. -/
theorem radial_165 (hS : Body S) (hR : Width S R) (hp : p ∈ S)
    (hQ : quad N p = b₁ j g * V) (hmean : avg S (quad N) = 5*j/4)
    (hj₀ : 1/5 ≤ j₀) (hjj : j₀ ≤ j) (hj : j ≤ 8/25)
    (hg₀ : 1/4 ≤ g₀) (hgg : g₀ ≤ g) (hg : g ≤ 1/2) (hV : V ∈ Icc (3:ℝ) 6) :
    W₀ j₀ g₀ V ^ 3 / 165 ≤ avg S (errorSq N (5*j/4) R) := by
  rcases (W₀_nonneg j₀ g₀ V).eq_or_lt with hz | hw
  · rw [← hz, zero_pow (by decide : 3 ≠ 0), zero_div]
    exact Chord.Stats.average_nonneg hS (fun _ _ => sq_nonneg _)
  have hwl := W₀_upper hj₀ (hjj.trans hj) (hgg.trans hg) hV
  let L := Real.sqrt (W₀ j₀ g₀ V / (11/5))
  have hL : 0 < L := by unfold L; positivity
  have hsq : L^2 = W₀ j₀ g₀ V / (11/5) := Real.sq_sqrt (by positivity)
  have h1 : L ≤ 1 := by nlinarith only [hsq,hwl]
  have hM : 0 < quad N p := by
    rw [hQ]
    exact mul_pos (by unfold b₁; linarith) (by linarith [hV.1])
  have hA : 2/3+5*j/4-quad N p ≤ -3*(11/5)*L^2/5 := by
    rw [hQ, hsq]
    linarith only [intercept hjj hgg hV.1 hw]
  have hm : 2*(5*j/4)+2*quad N p/3 ≤ 11/5 := by
    rw [hQ]
    linarith only [hj,parameter_bound hj hg hV]
  have he : W₀ j₀ g₀ V ^ 3 / 165 = (11/5:ℝ)^2 * L^6 / 75 := by
    rw [show L^6 = (L^2)^3 by ring, hsq]
    ring
  rw [he]
  exact radial_loss hS hR hp hM hmean (by norm_num) hL h1 hA hm

theorem tangent (j₀ g₀ V : ℝ) :
    W₀ j₀ g₀ (28/5)^3/165 + p₀ j₀ g₀ * (V-28/5) ≤ W₀ j₀ g₀ V^3/165 := by
  let H := W₀ j₀ g₀ (28/5)
  let W := W₀ j₀ g₀ V
  have hh : 0 ≤ H := W₀_nonneg _ _ _
  have hw : 0 ≤ W := W₀_nonneg _ _ _
  change H^3/165 + 5*b₁ j₀ g₀*H^2/165 * (V-28/5) ≤ W^3/165
  rcases hh.eq_or_lt with hz | hpos
  · rw [← hz]
    norm_num
    positivity
  have h : 0 < b₁ j₀ g₀ * (28/5) - 5*j₀/4 - 2/3 := by
    by_contra! h
    unfold H W₀ at hpos
    rw [max_eq_right h, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hl : H + 5/3 * b₁ j₀ g₀ * (V-28/5) ≤ W := by
    unfold H W W₀
    rw [max_eq_left h.le]
    linarith only [le_max_left (b₁ j₀ g₀ * V - 5*j₀/4 - 2/3) 0]
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg H),
    mul_nonneg (sq_nonneg (W-H)) (show 0 ≤ W+2*H by positivity)]

/-- Eliminate V by completing the square after taking the cubic tangent. -/
theorem gain_le (j₀ : ℝ) (hg₀ : 0 < g₀) (V : ℝ) :
    gain j₀ g₀ ≤ 2 * (g₀^2 * (6-V)^2 / 60 + W₀ j₀ g₀ V^3/165) := by
  have hs : p₀ j₀ g₀ * (6-V) - g₀^2 * (6-V)^2 / 60 ≤ 15*(p₀ j₀ g₀)^2/g₀^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (g₀^2 * (6-V) - 30*p₀ j₀ g₀)]
  unfold gain
  linarith only [hs,tangent j₀ g₀ V]

end PlanarLoss
end Segments
