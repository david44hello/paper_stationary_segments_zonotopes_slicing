-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.AxisChord
public import Segments.FourCorner
public import Segments.FromReplay

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

set_option autoImplicit false

namespace Four
open Chord Chord.Stats Chord.Forward Spectral

variable {Q : Set (Vec 3)} {m r : Vec 3 → ℝ} {b ρ : ℝ}

/-- The two bounds from the range of the normalized chord radius. -/
theorem spectrum (hd : Data Q m r b) (hb : 0 < b)
    (hK : Body (band Q m r)) (hi : cov (band Q m r) = 1)
    (hl : ∀ x ∈ Q, 2/5 ≤ R Q r x)
    (hρ : 0 < ρ) (hpeak : R Q r 0 ≤ ρ) (i : Fin 3) :
    1 / ρ ≤ 1 + p hd.body.cov_posDef i ∧ q hd.body.cov_posDef i ≤ 3/5 := by
  let hc := hd.body.cov_posDef
  let v := eigenvector hc i
  let a := hc.isHermitian.eigenvalues i
  have ha : 0 < a := hc.eigenvalues_pos i
  have hv : dotProduct v v = 1 := normSq_eigenvector hc i
  have he : (cov Q).mulVec v = a • v :=
    (congrArg (fun C : Mat 3 => C.mulVec v) (diagonalize_C hc)).trans
      (fromDiagonal_mulVec hc _ i)
  have hav : avg Q (fun x => dotProduct v x ^ 2) = a := by
    rw [← quad_cov_eq_avg_sq hd.body.compact, quad, he, dotProduct_smul,
      smul_eq_mul, hv, mul_one]
  have hw := Axis.weighted_dot hd (horizontal hd hb hK hi) v
  rw [show normSq v = 1 from hv] at hw
  have hci : Continuous (fun x : Vec 3 => dotProduct v x) :=
    continuous_const.dotProduct continuous_id
  have hj (k : ℝ) : IntegrableOn (fun x => k * dotProduct v x ^ 2) Q :=
    ContinuousOn.integrableOn_compact hd.body.compact (by fun_prop)
  have hk : IntegrableOn (fun x => R Q r x * dotProduct v x ^ 2) Q :=
    int_data hd (fun x _ y => y/avg Q r * dotProduct v x ^ 2) (by fun_prop)
  have hlow := avg_mono hd.body (hj (2/5)) hk (fun x hx =>
    mul_le_mul_of_nonneg_right (hl x hx) (sq_nonneg _))
  have hhigh := avg_mono hd.body hk (hj ρ) (fun x hx =>
    mul_le_mul_of_nonneg_right ((Axis.peak hd hb x hx).trans hpeak) (sq_nonneg _))
  rw [avg_mul,hav,hw] at hlow hhigh
  constructor
  · rw [one_add_p, div_le_iff₀ hρ, mul_comm]
    exact hhigh
  · change 1-a⁻¹ ≤ 3/5
    have h : 2/5 ≤ 1/a := (le_div_iff₀ ha).mpr hlow
    rw [one_div] at h
    linarith only [h]

end Four

end Segments
