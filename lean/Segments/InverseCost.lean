-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace Segments

private lemma log_lower_nonneg {p : ℝ} (hp : 0 ≤ p) :
    p - p ^ 2 / 2 + p ^ 3 / (3 * (1 + p)) ≤ Real.log (1 + p) := by
  let f : ℝ → ℝ :=
    fun x => Real.log (1 + x) - x + x ^ 2 / 2 - x ^ 3 / (3 * (1 + x))
  have hderiv (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt f (x ^ 3 / (3 * (1 + x) ^ 2)) x := by
    have hne : 1 + x ≠ 0 := by linarith
    have hlog :
        HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      convert
        (Real.hasDerivAt_log hne).comp x ((hasDerivAt_id x).const_add 1)
        using 1 <;>
        first
        | rfl
        | simp [one_div]
    dsimp only [f]
    convert
      ((hlog.sub (hasDerivAt_id x)).add
        (((hasDerivAt_id x).pow 2).div_const 2)).sub
        (((hasDerivAt_id x).pow 3).div
          (((hasDerivAt_id x).const_add 1).const_mul 3)
          (mul_ne_zero (by norm_num) hne)) using 1 <;>
      first
      | rfl
      | (dsimp; field_simp [hne]; ring)
  have hmono : MonotoneOn f (Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro x hx
      exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : 0 < x := by simpa using hx
      exact (hderiv x hx'.le).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0 < x := by simpa using hx
      rw [(hderiv x hx'.le).deriv]
      positivity
  have h := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hp hp
  dsimp [f] at h
  norm_num at h
  linarith

private lemma log_gap_nonpos {p : ℝ} (hp : -1 < p) (hp0 : p ≤ 0) :
    p - Real.log (1 + p) ≤ p ^ 2 / (2 * (1 + p)) := by
  let f : ℝ → ℝ :=
    fun x => x - Real.log (1 + x) - x ^ 2 / (2 * (1 + x))
  have hderiv (x : ℝ) (hx : -1 < x) :
      HasDerivAt f (x ^ 2 / (2 * (1 + x) ^ 2)) x := by
    have hne : 1 + x ≠ 0 := by linarith
    have hlog :
        HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      convert
        (Real.hasDerivAt_log hne).comp x ((hasDerivAt_id x).const_add 1)
        using 1 <;>
        first
        | rfl
        | simp [one_div]
    dsimp only [f]
    convert
      ((hasDerivAt_id x).sub hlog).sub
        (((hasDerivAt_id x).pow 2).div
          (((hasDerivAt_id x).const_add 1).const_mul 2)
          (mul_ne_zero (by norm_num) hne)) using 1 <;>
      first
      | rfl
      | (dsimp; field_simp [hne]; ring)
  have hmono : MonotoneOn f (Ioi (-1 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · intro x hx
      exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : -1 < x := by simpa using hx
      exact (hderiv x hx').differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : -1 < x := by simpa using hx
      rw [(hderiv x hx').deriv]
      positivity
  have h := hmono hp (show (0 : ℝ) ∈ Ioi (-1) by norm_num) hp0
  dsimp [f] at h
  norm_num at h
  linarith

theorem inverse_eigen_cost {p r : ℝ} (hp : -1 < p) (hr : 0 ≤ r) (hpr : p ≤ r) :
    p - Real.log (1+p) ≤ (p/(1+p))^2*(1+r)*(1/2+r/6) := by
  have hpos : 0 < 1 + p := by linarith
  have hne : 1 + p ≠ 0 := ne_of_gt hpos
  by_cases hp0 : 0 ≤ p
  · have hlog := log_lower_nonneg hp0
    have hmon :
        (1 + p) * (1 / 2 + p / 6) ≤
          (1 + r) * (1 / 2 + r / 6) := by
      apply mul_le_mul
      · linarith
      · linarith
      · linarith
      · linarith
    calc
      p - Real.log (1 + p) ≤ p ^ 2 / 2 - p ^ 3 / (3 * (1 + p)) := by
        linarith
      _ = (p / (1 + p)) ^ 2 * ((1 + p) * (1 / 2 + p / 6)) := by
        field_simp [hne]; ring
      _ ≤ (p / (1 + p)) ^ 2 * ((1 + r) * (1 / 2 + r / 6)) :=
        mul_le_mul_of_nonneg_left hmon (sq_nonneg _)
      _ = (p / (1 + p)) ^ 2 * (1 + r) * (1 / 2 + r / 6) := by
        ring
  · have hpnonpos : p ≤ 0 := by linarith
    have hprod : (1 + p) * p ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpos.le hpnonpos
    have hdd : (1 + p) ^ 2 ≤ 1 + p := by
      nlinarith only [hprod]
    have hcomp :
        p ^ 2 / (2 * (1 + p)) ≤ p ^ 2 / (2 * (1 + p) ^ 2) := by
      apply (div_le_div_iff₀
        (by positivity : (0 : ℝ) < 2 * (1 + p))
        (by positivity : (0 : ℝ) < 2 * (1 + p) ^ 2)).2
      have hmul := mul_le_mul_of_nonneg_left hdd (sq_nonneg p)
      nlinarith only [hmul]
    have hrbound : (1 / 2 : ℝ) ≤ (1 + r) * (1 / 2 + r / 6) := by
      nlinarith [sq_nonneg r]
    calc
      p - Real.log (1 + p) ≤ p ^ 2 / (2 * (1 + p)) :=
        log_gap_nonpos hp hpnonpos
      _ ≤ p ^ 2 / (2 * (1 + p) ^ 2) := hcomp
      _ = (p / (1 + p)) ^ 2 * (1 / 2) := by
        field_simp [hne]
      _ ≤ (p / (1 + p)) ^ 2 * ((1 + r) * (1 / 2 + r / 6)) :=
        mul_le_mul_of_nonneg_left hrbound (sq_nonneg _)
      _ = (p / (1 + p)) ^ 2 * (1 + r) * (1 / 2 + r / 6) := by
        ring

end Segments
