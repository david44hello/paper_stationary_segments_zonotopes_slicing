-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.VariationMoments
public import Segments.StrictFactor

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set MeasureTheory
namespace Segments

-- Appendix A.6. First variation and strict positivity.
namespace Variation

private theorem M1 (i : ℕ) (s : ℝ) :
    polarM1 i (tent s) = moment i 0 s s := by
  simp only [polarM1, moment, pow_zero, mul_one]

private theorem M2 (i : ℕ) (s t : ℝ) :
    polarM2 i (tent s) (tent t) = moment i 1 s t / 2 := by
  simp only [polarM2, moment, pow_one]

private theorem M2_swap (s t : ℝ) (i : ℕ) :
    moment i 1 t s = moment i 1 s t := by
  unfold moment
  apply integral_congr_ae
  filter_upwards with x
  ring

private theorem M3 (i : ℕ) (s t : ℝ) :
    polarM3 i (tent s) (tent s) (tent t) = moment i 2 s t / 3 := by
  simp only [polarM3, moment, sq, ← mul_assoc]

private theorem M3_first (s t : ℝ) (i : ℕ) :
    polarM3 i (tent t) (tent s) (tent s) = moment i 2 s t / 3 := by
  unfold polarM3 moment
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  ring

private theorem M3_second (s t : ℝ) (i : ℕ) :
    polarM3 i (tent s) (tent t) (tent s) = moment i 2 s t / 3 := by
  unfold polarM3 moment
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  ring

/-- Product rule for the planar gap. Upper-case arguments are the seven normalized
moments, lower-case arguments their unnormalized single-tent replacements. -/
def variation (D E F G H I J d e f g h i j : ℝ) : ℝ :=
  14 * (2*E*e*I + E^2*i - e*G^2 - 2*E*G*g)
    - 5 * (d*(F*I - 2*G*H + E*J) + D*(f*I + F*i - 2*(g*H + G*h) + e*J + E*j))

/-- The five assignments of the exceptional tent give the exact product rule. -/
theorem four_eq_variation (s t : ℝ) :
    5 * polarTent ![s, s, s, s, t] =
      variation (moment 0 0 s s) (moment 2 0 s s) (moment 4 0 s s)
        (moment 1 1 s s / 2) (moment 3 1 s s / 2) (moment 0 2 s s / 3) (moment 2 2 s s / 3)
        (moment 0 0 t t) (moment 2 0 t t) (moment 4 0 t t)
        (moment 1 1 s t) (moment 3 1 s t) (moment 0 2 s t) (moment 2 2 s t) := by
  rw [polarTent_four_eq, Fin.sum_univ_five]
  norm_num [polarRaw, M1, M2, M2_swap s t, M3, M3_first s t, M3_second s t]
  unfold variation
  ring

end Variation

open Variation

/-- Appendix A.6, the four equal tents identity, including the endpoint s = -1. -/
theorem polarTent_first_variation {s t : ℝ} (hs : -1 ≤ s) (hst : s < t) (ht : t < 1) :
    5 * polarTent ![s, s, s, s, t] =
      (t-s)^2*(1-t)*(s^2+6*s*t-6*s+12*t^2+6*t+1)/(108*(1-s)^2*(1+t)) := by
  obtain ⟨hD, hE, hF, hG, hH, hI, hJ⟩ := diagonal hs (hst.trans ht)
  obtain ⟨hd, he, hf, _⟩ := diagonal (hs.trans hst.le) ht
  rw [four_eq_variation, hD, hE, hF, hG, hH, hI, hJ, hd, he, hf,
    moment_G₁ hs hst ht, moment_H₁ hs hst ht, moment_I₁ hs hst ht, moment_J₁ hs hst ht]
  have hm : 0 < 1-s := by linarith
  have hp : 0 < 1+t := by linarith
  unfold variation
  field_simp
  ring

/-- Strictness is independent of nonnegativity on general tuples. -/
theorem polarStrict : PolarStrict := by
  intro s t hs hst ht
  have h := tent_first_variation_pos hs hst ht
  rw [← polarTent_first_variation hs hst ht] at h
  exact pos_of_mul_pos_right h (by norm_num)

/-- Four repeated knots and any distinct interior fifth knot, in either order. -/
theorem polarTent_four_pos {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Ioo (-1 : ℝ) 1) (hne : s ≠ t) :
    0 < polarTent ![s, s, s, s, t] :=
  polarTent_pos_of_distinct polarStrict hs ht hne

end Segments
