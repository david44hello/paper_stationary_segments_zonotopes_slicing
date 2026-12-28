-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Polar

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set MeasureTheory
namespace Segments

-- Appendix A.6. Split the moment integrals at both knots.
namespace Variation

open Polar intervalIntegral

/-- The unnormalized moment with m copies of the first tent and one of the second. -/
def moment (i m : ℕ) (s t : ℝ) : ℝ :=
  ∫ x in Icc (-1 : ℝ) 1, x ^ i * tent s x ^ m * tent t x

private def piece (i m : ℕ) (u v a b : ℝ) : ℝ :=
  ∫ x in a..b, x ^ i * (1 + u*x) ^ m * (1 + v*x)

/-- Open interval congruence also covers all collapsed pieces at coincident or end knots. -/
private theorem split_moment (i m : ℕ) {s t : ℝ} (hs : -1 ≤ s) (hst : s ≤ t) (ht : t < 1) :
    moment i m s t =
      piece i m 1 1 (-1) s / ((1+s)^m * (1+t)) +
      piece i m (-1) 1 s t / ((1-s)^m * (1+t)) +
      piece i m (-1) (-1) t 1 / ((1-s)^m * (1-t)) := by
  have hc : Continuous (fun x => x ^ i * tent s x ^ m * tent t x) :=
    ((continuous_id.pow i).mul ((continuous_tent_graph s).pow m)).mul (continuous_tent_graph t)
  rw [moment, integral_Icc_eq_integral_Ioc, ← integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← integral_add_adjacent_intervals (hc.intervalIntegrable (-1) t) (hc.intervalIntegrable t 1),
    ← integral_add_adjacent_intervals (hc.intervalIntegrable (-1) s) (hc.intervalIntegrable s t)]
  unfold piece
  simp only [← intervalIntegral.integral_div]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · apply integral_congr_Ioo_of_le hs
    intro x hx
    dsimp only
    rw [tent_left (hx.1.trans hx.2) (hst.trans ht.le) hx.2.le,
        tent_left ((hx.1.trans hx.2).trans_le hst) ht.le (hx.2.le.trans hst),
        div_pow, ← mul_div_assoc (x^i), div_mul_div_comm, one_mul]
  · apply integral_congr_Ioo_of_le hst
    intro x hx
    dsimp only
    rw [tent_right hs (hst.trans_lt ht) hx.1.le,
        tent_left ((hs.trans_lt hx.1).trans hx.2) ht.le hx.2.le,
        div_pow, ← mul_div_assoc (x^i), div_mul_div_comm, neg_one_mul, one_mul, ← sub_eq_add_neg]
  · apply integral_congr_Ioo_of_le ht.le
    intro x hx
    dsimp only
    rw [tent_right hs (hst.trans_lt ht) (hst.trans hx.1.le),
        tent_right (hs.trans hst) ht hx.1.le,
        div_pow, ← mul_div_assoc (x^i), div_mul_div_comm, neg_one_mul, ← sub_eq_add_neg]

/-- All pieces are a monomial times a polynomial of degree at most three. -/
private theorem eval_piece (i m : ℕ) (u v a b A B C : ℝ)
    (h : ∀ x : ℝ, (1+u*x)^m * (1+v*x) = 1 + A*x + B*x^2 + C*x^3) :
    piece i m u v a b = monoInt i a b + A * monoInt (i+1) a b +
      B * monoInt (i+2) a b + C * monoInt (i+3) a b := by
  have hp (j : ℕ) : (∫ x in a..b, x^j) = monoInt j a b := by
    rw [integral_pow, monoInt]
  unfold piece
  calc
    _ = ∫ x in a..b, x^i + A * x^(i+1) + B * x^(i+2) + C * x^(i+3) := by
      apply integral_congr
      intro x _
      dsimp only
      rw [mul_assoc, h]
      ring
    _ = _ := by
      have hi (j : ℕ) : IntervalIntegrable (fun x => x^j) volume a b :=
        (continuous_id.pow j).intervalIntegrable _ _
      rw [integral_add (((hi i).add ((hi (i+1)).const_mul A)).add
            ((hi (i+2)).const_mul B)) ((hi (i+3)).const_mul C),
          integral_add ((hi i).add ((hi (i+1)).const_mul A)) ((hi (i+2)).const_mul B),
          integral_add (hi i) ((hi (i+1)).const_mul A)]
      simp only [intervalIntegral.integral_const_mul, hp]

private theorem piece_zero (i : ℕ) (u v a b : ℝ) :
    piece i 0 u v a b = monoInt i a b + v * monoInt (i+1) a b := by
  simpa only [zero_mul, add_zero] using eval_piece i 0 u v a b v 0 0 (by intro x; ring)

private theorem piece_one (i : ℕ) (u v a b : ℝ) :
    piece i 1 u v a b = monoInt i a b + (u+v) * monoInt (i+1) a b +
      u*v * monoInt (i+2) a b := by
  simpa only [zero_mul, add_zero] using eval_piece i 1 u v a b (u+v) (u*v) 0 (by intro x; ring)

private theorem piece_two (i : ℕ) (u v a b : ℝ) :
    piece i 2 u v a b = monoInt i a b + (2*u+v) * monoInt (i+1) a b +
      (u^2+2*u*v) * monoInt (i+2) a b + u^2*v * monoInt (i+3) a b :=
  eval_piece i 2 u v a b (2*u+v) (u^2+2*u*v) (u^2*v) (by intro x; ring)

variable {s t : ℝ}

/-- Extend the diagonal evaluations to the left endpoint using the collapsed split. -/
theorem diagonal (hs : -1 ≤ s) (hu : s < 1) :
    moment 0 0 s s = 1 ∧
    moment 2 0 s s = (1+s^2)/6 ∧
    moment 4 0 s s = (1+s^2+s^4)/15 ∧
    moment 1 1 s s / 2 = s/6 ∧
    moment 3 1 s s / 2 = s*(2*s^2+1)/30 ∧
    moment 0 2 s s / 3 = 1/6 ∧
    moment 2 2 s s / 3 = (6*s^2+1)/90 := by
  rcases hs.eq_or_lt with rfl | hs'
  · have h (i m : ℕ) := split_moment i m (le_refl (-1)) le_rfl hu
    norm_num [h, piece_zero, piece_one, piece_two, monoInt]
  simpa only [diag, moment, integral_Icc_eq_integral_Ioc,
    integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), Nat.cast_one, Nat.cast_ofNat,
    pow_succ, pow_zero, one_pow, one_mul, mul_one, div_one, ← mul_assoc]
    using diag_tent_values 1 (show s ∈ Ioo (-1 : ℝ) 1 from ⟨hs', hu⟩)

/-- In the first variation the number of replacement slots cancels the normalization. -/
theorem moment_G₁ (hs : -1 ≤ s) (hst : s < t) (ht : t < 1) :
    moment 1 1 s t =
      (-s^3 - s^2 + s - t^3 + t^2 + t) / (6 * (1-s) * (1+t)) := by
  rw [split_moment _ _ hs hst.le ht]
  have hp : 0 < 1 + t := by linarith
  have hm : 0 < 1 - t := by linarith
  have hsm : 0 < 1 - s := by linarith
  rcases hs.eq_or_lt with rfl | hs'
  · norm_num [piece_one, monoInt]
    field_simp
    ring
  have hsp : 0 < 1 + s := by linarith
  norm_num [piece_one, monoInt]
  field_simp
  ring

theorem moment_H₁ (hs : -1 ≤ s) (hst : s < t) (ht : t < 1) :
    moment 3 1 s t =
      (-2*s^5 - s^4 + s^3 - s^2 + s - 2*t^5 + t^4 + t^3 + t^2 + t) /
        (30 * (1-s) * (1+t)) := by
  rw [split_moment _ _ hs hst.le ht]
  have hp : 0 < 1 + t := by linarith
  have hm : 0 < 1 - t := by linarith
  have hsm : 0 < 1 - s := by linarith
  rcases hs.eq_or_lt with rfl | hs'
  · norm_num [piece_one, monoInt]
    field_simp
    ring
  have hsp : 0 < 1 + s := by linarith
  norm_num [piece_one, monoInt]
  field_simp
  ring

theorem moment_I₁ (hs : -1 ≤ s) (hst : s < t) (ht : t < 1) :
    moment 0 2 s t =
      (2*s^3 - 6*s + t^3 - 3*t^2 + 3*t + 3) / (6 * (1-s)^2 * (1+t)) := by
  rw [split_moment _ _ hs hst.le ht]
  have hp : 0 < 1 + t := by linarith
  have hm : 0 < 1 - t := by linarith
  have hsm : 0 < 1 - s := by linarith
  rcases hs.eq_or_lt with rfl | hs'
  · norm_num [piece_two, monoInt]
    field_simp
    ring
  have hsp : 0 < 1 + s := by linarith
  norm_num [piece_two, monoInt]
  field_simp
  ring

theorem moment_J₁ (hs : -1 ≤ s) (hst : s < t) (ht : t < 1) :
    moment 2 2 s t =
      (4*s^5 - 2*s^4 - 6*s^3 + 4*s^2 - 2*s + 2*t^5 - 4*t^4 + t^3 + t^2 + t + 1) /
        (30 * (1-s)^2 * (1+t)) := by
  rw [split_moment _ _ hs hst.le ht]
  have hp : 0 < 1 + t := by linarith
  have hm : 0 < 1 - t := by linarith
  have hsm : 0 < 1 - s := by linarith
  rcases hs.eq_or_lt with rfl | hs'
  · norm_num [piece_two, monoInt]
    field_simp
    ring
  have hsp : 0 < 1 + s := by linarith
  norm_num [piece_two, monoInt]
  field_simp
  ring

end Variation
end Segments
