-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.ThreePairMoment
public import Segments.ThreePairTail

@[expose] public section
noncomputable section
namespace Segments
namespace ThreePair

set_option autoImplicit false
open Set MeasureTheory

open Chord Chord.Stats Chord.Forward
variable {Q : Set (Vec 2)} {m r : Vec 2 → ℝ} {b c δ : ℝ}

variable {A : ℝ}

/-- A violation of the half-height bound forces a large weighted moment
by using full pairing at the slightly lower threshold b'. -/
theorem threeother (hd : Data Q m r b) (hb : 0 < b)
    (hl : ∀ x ∈ Q, 1/3 ≤ R Q r x) (H : Cap.Matched Q (Stats.residual Q r (2/3)) c)
    (hA : 0 ≤ A) (ha : A < 1/6) (heq : R Q r 0 = 1+A)
    (hf : 0.30 * (u Q r * z Q r) < avg Q (fun x => m x^2) - 2*s Q m r) :
    (1.7+9*A) * (u Q r * z Q r) ≤ s Q m r := by
  let e := (2/3+A)/5
  let d := 1/3 + e
  have he : 0 < e := by unfold e; positivity
  have hd' : 0 < d := by unfold d; positivity
  have hd'' : 0 < 1-2*d := by unfold d e; linarith
  have hz := z_pos H
  have hu : 0 ≤ u Q r := by unfold u; positivity
  have h := full_z hd hb hl H he (by unfold e; linarith) (by unfold e; linarith)
  apply le_of_mul_le_mul_left _ hd''
  unfold d e at *
  linarith only [h, mul_le_mul_of_nonneg_left hf.le hd'.le,
    mul_le_mul_of_nonneg_right (other_scalar hA ha.le) (mul_nonneg hu hz.le)]

theorem midpoint_le (hd : Data Q m r b) (hb : 0 < b) (ho : Orthogonal Q m r)
    (hl : ∀ x ∈ Q, 1/3 ≤ R Q r x) (hA : 0 ≤ A) (ha : A ≤ 1/6)
    (heq : R Q r 0 = 1+A)
    (hs : (1.7+9*A) * (u Q r * z Q r) ≤ s Q m r) :
    ∀ x ∈ Q, |m x| ≤ avg Q r * (2/3 + A + (3*A + 0.046)) := by
  let t := max 0 (13/60 - 2*A)
  have ht : 13/60-2*A ≤ t := le_max_right _ _
  have hz : 0 ≤ z Q r := average_nonneg hd.body (fun x _ => sq_nonneg (R Q r x-1))
  have hp := avg_r_pos hb hd
  obtain ⟨l,hl'⟩ := support hd
  have hbound : avg Q (fun x => R Q r x * l x^2) ≤ (avg Q r)^2 * (A^2 + A*t^2) := by
    have hw := third_le hd hb heq t
    unfold u at hs
    linarith only [hs, shear_moment hd hb ho heq l hl',
      mul_le_mul_of_nonneg_left hw (sq_nonneg (avg Q r)),
      mul_le_mul_of_nonneg_left ht (mul_nonneg (sq_nonneg (avg Q r)) hz)]
  intro x hx
  have hsq : (l x)^2 ≤ (avg Q r * (3*A + 0.046))^2 := by
    refine (radius hd hb l hx).trans ?_
    have hsc : 10*(A^2 + A*t^2) ≤ (3*A + 0.046)^2 := shear_scalar hA ha
    linarith only [hbound, mul_le_mul_of_nonneg_left hsc (sq_nonneg (avg Q r))]
  have hlx : |l x| ≤ avg Q r * (3*A + 0.046) := by
    simpa only [abs_of_nonneg (show 0 ≤ avg Q r * (3*A + 0.046) by positivity)]
      using sq_le_sq.mp hsq
  have hpeak : r 0 = (1+A) * avg Q r := (div_eq_iff hp.ne').mp heq
  have hlow := (le_div_iff₀ hp).mp (hl x hx)
  linarith only [hlx,hl' x hx, hpeak, hlow, abs_sub_abs_le_abs_sub (m x) (l x)]

/-- Section 7, (threemid) with (threehalf), using only mixed moment
orthogonality from the covariance normalization. -/
theorem threehalf_of_orthogonal (hd : Data Q m r b) (hb : 0 < b)
    (hl : ∀ x ∈ Q, 1/3 ≤ R Q r x) (H : Cap.Matched Q (Stats.residual Q r (2/3)) c)
    (ho : Orthogonal Q m r) :
    avg Q (fun x => m x^2) ≤ (s Q m r + u Q r * (0.15 * z Q r)) / (1/2) := by
  rcases le_or_gt (1 + 1/6) (R Q r 0) with hp|hp
  · exact threehalf_of_peak hd hb hl H hp
  let A := R Q r 0 - 1
  have hA : 0 ≤ A := sub_nonneg.mpr (peak_one hd hb)
  have ha : A < 1/6 := by unfold A; linarith
  have heq : R Q r 0 = 1+A := by unfold A; ring
  by_contra! hfail
  have hf : 0.30 * (u Q r * z Q r) < avg Q (fun x => m x^2) - 2*s Q m r := by
    linarith only [hfail]
  have hs := threeother hd hb hl H hA ha heq hf
  have hm := midpoint_le hd hb ho hl hA ha.le heq hs
  have h := threeshort hd hb hl H (e := (1/2+A)/4) (by positivity) (by linarith)
    (by linarith) (by linarith) hm
  have hz := z_pos H
  have hu : 0 ≤ u Q r := by unfold u; positivity
  exact hf.not_ge (h.trans (mul_le_mul_of_nonneg_right (short_scalar hA)
    (mul_nonneg hu hz.le)))

/-- The half-height estimate for the normalized body in dimension three. -/
theorem threehalf (hd : Data Q m r b) (hb : 0 < b)
    (hl : ∀ x ∈ Q, 1/3 ≤ R Q r x) (H : Cap.Matched Q (Stats.residual Q r (2/3)) c)
    (hK : Body (band Q m r)) (hi : cov (band Q m r) = 1) :
    avg Q (fun x => m x^2) ≤ (s Q m r + u Q r * (0.15 * z Q r)) / (1/2) :=
  threehalf_of_orthogonal hd hb hl H (orthogonal_of_cov hd hb hK hi)

/-- Both fields needed by Three.Midpoints, in order and with the same rational
constants. The lower bound is written as in the normalized body hypotheses. -/
theorem midpoints (hd : Data Q m r b) (hb : 0 < b)
    (hK : Body (band Q m r)) (hi : cov (band Q m r) = 1)
    (hl : ∀ x ∈ Q, 1-2/3 ≤ R Q r x) (H : Cap.Matched Q (Stats.residual Q r (2/3)) c) :
    avg Q (fun x => m x^2) ≤ (s Q m r + u Q r * (3/20*z Q r))/(1/2) ∧
    ∀ δ : ℝ, 0 < δ ∧ δ ≤ min (1/3) (1/(5*Cap.P 2 c)) →
      avg Q (fun x => m x^2) ≤
        (s Q m r + u Q r * (6 * Cap.m 2 c * (2/3)^3 * δ^4 * (66/25))) / (1/3 + 2/3*δ) := by
  rw [show (1:ℝ)-2/3 = 1/3 by norm_num] at hl
  constructor
  · rw [show (3:ℝ)/20 = 0.15 by norm_num]
    exact threehalf hd hb hl H hK hi
  · intro δ hδ
    rw [show (66:ℝ)/25 = 2.64 by norm_num]
    exact threemid hd hb hl H hδ.1 hδ.2

end ThreePair
end Segments

