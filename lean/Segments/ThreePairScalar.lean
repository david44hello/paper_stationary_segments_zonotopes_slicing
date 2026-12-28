-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section
namespace Segments
namespace ThreePair

set_option autoImplicit false
open Set MeasureTheory

/-! The constants in the half-height argument. Three polynomial estimates
replace the grid over the excess peak. -/

variable {A : ℝ}

theorem other_scalar (hA : 0 ≤ A) (ha : A ≤ 1/6) :
    let e := (2/3 + A)/5
    let b := 1/3 + e
    (1-2*b) * (1.7 + 9*A) + 243/8 * 2.64 * e^4 ≤ b * 0.30 := by
  dsimp only
  have h₁ := mul_le_mul_of_nonneg_left ha (sq_nonneg A)
  have h₂ := mul_le_mul_of_nonneg_left ha (pow_nonneg hA 3)
  linarith only [h₁,h₂,sq_nonneg A,sq_nonneg (A-0.002)]

theorem shear_scalar (hA : 0 ≤ A) (ha : A ≤ 1/6) :
    10 * (A^2 + A * (max 0 (13/60 - 2*A))^2) ≤ (3*A + 0.046)^2 := by
  rcases le_total (13/60 - 2*A) 0 with h|h
  · rw [max_eq_left h]
    linarith only [hA, mul_le_mul_of_nonneg_left ha hA]
  · rw [max_eq_right h]
    have hi : A ≤ 13/120 := by linarith only [h]
    linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg (A-0.015)),
      sq_nonneg (A-0.015), sq_nonneg (A-0.02), sq_nonneg (A-0.01)]

theorem short_scalar (hA : 0 ≤ A) :
    let e := (1/2 + A)/4
    let C := 2/3 + A + (3*A + 0.046)
    243/4 * (2.64 * e^4 + C^2 * ((1/6)^2 - e^2)/2) ≤ 0.30 := by
  dsimp only
  linarith only [mul_nonneg hA (sq_nonneg (A-0.075)), sq_nonneg (A-0.075),
    sq_nonneg (A-0.073), sq_nonneg ((A-0.075)^2)]

end ThreePair
end Segments

