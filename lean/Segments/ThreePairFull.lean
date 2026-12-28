-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.ThreePairGrid
public import Segments.Radial
public import Segments.TailCost
public import Segments.Centered

@[expose] public section
noncomputable section
namespace Segments
namespace ThreePair

set_option autoImplicit false
open Set MeasureTheory

open Chord Chord.Stats Chord.Forward
variable {Q : Set (Vec 2)} {m r : Vec 2 → ℝ} {b c δ : ℝ}

theorem z_eq (H : Cap.Matched Q (Stats.residual Q r (2/3)) c) :
    z Q r = (2/3)^2 * Cap.v 2 c := by
  rw [H.variance]
  simp only [Stats.residual, add_sub_cancel_left, div_pow, avg, integral_div, z]
  ring

theorem z_pos (H : Cap.Matched Q (Stats.residual Q r (2/3)) c) :
    0 < z Q r := by
  rw [z_eq H]
  exact mul_pos (by norm_num) (Cap.tail_v_pos (by decide) H.param)

theorem m_le (H : Cap.Matched Q (Stats.residual Q r (2/3)) c) :
    2 * Cap.m 2 c ≤ 27/4 * z Q r := by
  rw [z_eq H]
  have h := Cap.h_mul_m_le_three_mul_v 2 H.param
  push_cast at h
  linarith

/-- Pair all deficits for a threshold allowed by the actual peak. -/
theorem full (hd : Data Q m r b) (hb : 0 < b)
    (hl : ∀ x ∈ Q, 1/3 ≤ R Q r x) (H : Cap.Matched Q (Stats.residual Q r (2/3)) c)
    (hδ : 0 < δ) (hsmall : δ ≤ 1/3)
    (hpeak : 1/3 + 5 * (2/3) * δ ≤ R Q r 0) :
    (1/3 + 2/3*δ) * avg Q (fun x => m x^2) - s Q m r ≤
      u Q r * (6 * Cap.m 2 c * (2/3)^3 * δ^4 * 2.64) := by
  have hr := Radial.hrad hd (by decide) hb (by norm_num : (0:ℝ) < 2/3) hδ
    (d := 1/3) (by push_cast; linarith) hl
  have he : (fun x => (R Q r x - 1/3)/(2/3)) = Stats.residual Q r (2/3) := by
    funext x
    unfold Stats.residual
    ring
  have ht := H.pair_htail hδ hsmall
  rw [Pair.integral_tailCost_of_le _ hδ hsmall, ← he] at ht
  have hi := ht.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left integral_Phi_le hδ.le)
    (mul_nonneg (Nat.cast_nonneg _) (Cap.tail_m_pos 2 H.param).le))
  exact (hr.trans (mul_le_mul_of_nonneg_left hi (by positivity))).trans_eq
    (by unfold u; push_cast; ring)

/-- Section 7, (threemid) with (threefull). -/
theorem threemid (hd : Data Q m r b) (hb : 0 < b)
    (hl : ∀ x ∈ Q, 1/3 ≤ R Q r x) (H : Cap.Matched Q (Stats.residual Q r (2/3)) c)
    (hδ : 0 < δ) (hsmall : δ ≤ min (1/3) (1/(5 * Cap.P 2 c))) :
    avg Q (fun x => m x^2) ≤
      (s Q m r + u Q r * (6 * Cap.m 2 c * (2/3)^3 * δ^4 * 2.64)) / (1/3 + 2/3*δ) := by
  have hcut := H.peak
  unfold Stats.residual at hcut
  rw [div_div_eq_mul_div] at hcut
  have hp : 1/3 + 5 * (2/3) * δ ≤ R Q r 0 := by
    have hh : δ ≤ 1 / Cap.P 2 c / 5 := by
      rw [div_div, mul_comm (Cap.P 2 c)]
      exact (le_min_iff.mp hsmall).2
    linarith
  rw [le_div_iff₀ (by positivity), mul_comm]
  linarith only [full hd hb hl H hδ (le_min_iff.mp hsmall).1 hp]

/-- Full pairing expressed using the base variance. -/
theorem full_z (hd : Data Q m r b) (hb : 0 < b)
    (hl : ∀ x ∈ Q, 1/3 ≤ R Q r x) (H : Cap.Matched Q (Stats.residual Q r (2/3)) c)
    {e : ℝ} (he : 0 < e) (hs : e ≤ 2/9) (hp : 1/3 + 5*e ≤ R Q r 0) :
    (1/3 + e) * avg Q (fun x => m x^2) - s Q m r ≤
      (243/8 * 2.64 * e^4) * (u Q r * z Q r) := by
  have hr := full hd hb hl H (δ := 3/2*e) (by positivity) (by linarith) (by linarith)
  rw [show (2:ℝ)/3*(3/2*e) = e by ring] at hr
  refine hr.trans ?_
  have hu : 0 ≤ u Q r := by unfold u; positivity
  linarith only [mul_le_mul_of_nonneg_left (m_le H)
    (show 0 ≤ u Q r * e^4 by positivity)]

theorem threehalf_of_peak (hd : Data Q m r b) (hb : 0 < b)
    (hl : ∀ x ∈ Q, 1/3 ≤ R Q r x) (H : Cap.Matched Q (Stats.residual Q r (2/3)) c)
    (hp : 1 + 1/6 ≤ R Q r 0) :
    avg Q (fun x => m x^2) ≤ (s Q m r + u Q r * (0.15 * z Q r)) / (1/2) := by
  have hz := z_pos H
  have hu : 0 ≤ u Q r := by unfold u; positivity
  have hr := full_z hd hb hl H (e := 1/6) (by norm_num) (by norm_num) (by linarith)
  linarith only [hr, mul_nonneg hu hz.le]

end ThreePair
end Segments

