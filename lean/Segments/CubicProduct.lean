-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

theorem centered_product_lower {a b c g t : ℝ} (hs : a+b+c = 0)
    (ht : t = a^2+b^2+c^2) :
    g^3-g*t/2-t*Real.sqrt (t/6)/3 ≤ (g+a)*(g+b)*(g+c) := by
  have hc : c = -a - b := by
    linarith only [hs]
  have ht0 : 0 ≤ t := by
    rw [ht]
    positivity
  have hdisc :
      t^3 / 2 - 27 * (a*b*c)^2 =
        (a-b)^2 * (b-c)^2 * (c-a)^2 := by
    rw [ht, hc]
    ring
  have hd : 0 ≤ t^3 / 2 - 27 * (a*b*c)^2 := by
    rw [hdisc]
    positivity
  have hsqrt : (Real.sqrt (t/6))^2 = t/6 :=
    Real.sq_sqrt (by positivity)
  have hscale :
      (t * Real.sqrt (t/6) / 3)^2 = t^3 / 54 := by
    calc
      (t * Real.sqrt (t/6) / 3)^2 =
          t^2 * (Real.sqrt (t/6))^2 / 9 := by ring
      _ = t^3 / 54 := by
        rw [hsqrt]
        ring
  have hsq : (a*b*c)^2 ≤ (t * Real.sqrt (t/6) / 3)^2 := by
    rw [hscale]
    nlinarith only [hd]
  have hnonneg : 0 ≤ t * Real.sqrt (t/6) / 3 := by
    positivity
  have hprod : -(t * Real.sqrt (t/6) / 3) ≤ a*b*c := by
    by_contra h
    have hx : a*b*c < -(t * Real.sqrt (t/6) / 3) :=
      lt_of_not_ge h
    have hpos :
        0 < (-(t * Real.sqrt (t/6) / 3) - a*b*c) *
          (t * Real.sqrt (t/6) / 3 - a*b*c) := by
      apply mul_pos
      · linarith only [hx]
      · linarith only [hx, hnonneg]
    nlinarith only [hpos, hsq]
  have hexpand :
      (g+a)*(g+b)*(g+c) = g^3 - g*t/2 + a*b*c := by
    rw [ht, hc]
    ring
  rw [hexpand]
  linarith only [hprod]

end Segments
