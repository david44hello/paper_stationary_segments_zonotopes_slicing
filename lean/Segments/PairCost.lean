-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

theorem radial_pair_cost {x y J p a B σ ρ : ℝ} (ha : 0 ≤ a) (hJ : 1 < J)
    (h : |x-y| ≤ p*(B+a)*(1-σ/ρ)) :
    a*(x^2-J*y^2) ≤ p^2*a*(B+a)^2*(1-σ/ρ)^2/(1-1/J) := by
  have hJ0 : 0 < J := by linarith
  have hJm1 : 0 < J - 1 := by linarith
  have ht : 0 ≤ p * (B + a) * (1 - σ / ρ) :=
    le_trans (abs_nonneg (x - y)) h
  have hsq :
      (x - y) ^ 2 ≤ (p * (B + a) * (1 - σ / ρ)) ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr h)
      (add_nonneg ht (abs_nonneg (x - y)))
    nlinarith only [hp, sq_abs (x - y)]
  have hscaled :
      a * (x ^ 2 - J * y ^ 2) * (J - 1) ≤
        J * (p ^ 2 * a * (B + a) ^ 2 * (1 - σ / ρ) ^ 2) := by
    have hs := mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (le_of_lt hJ0) ha)
    have hc := mul_nonneg ha (sq_nonneg (x - J * y))
    nlinarith only [hs, hc]
  calc
    a * (x ^ 2 - J * y ^ 2) ≤
        (J * (p ^ 2 * a * (B + a) ^ 2 * (1 - σ / ρ) ^ 2)) / (J - 1) :=
      (le_div_iff₀ hJm1).2 hscaled
    _ = p ^ 2 * a * (B + a) ^ 2 * (1 - σ / ρ) ^ 2 / (1 - 1 / J) := by
      field_simp [ne_of_gt hJ0, ne_of_gt hJm1]

theorem radial_pair_tie {x y p a B ρ : ℝ} (hρ : 0 < ρ)
    (h : |x-y| ≤ p*(B+a)*(1-ρ/ρ)) :
    a*(x^2-y^2) ≤ 0 := by
  have habs : |x - y| ≤ 0 := by
    simpa [div_self (ne_of_gt hρ)] using h
  have hxy : x = y :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm habs (abs_nonneg (x - y))))
  subst x
  simp

end Segments
