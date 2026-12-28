-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Uniform
public import Segments.StationarityDet
public import Segments.StationarityVariation

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
namespace Chord

variable {h : ℕ} {Q : Set (Vec h)} {m r : Vec h → ℝ} {b : ℝ}

theorem sum_sliceSlope (m r : Vec h → ℝ) (x : Vec h) :
    ∑ i : Fin (h+1), sliceSlope m r i i x =
      2 * (normSq x + m x ^ 2 + r x ^ 2) := by
  simp [sliceSlope, Fin.sum_univ_succ, normSq, dotProduct, ← Finset.mul_sum]
  ring

/-- Section 2 stationarity identity for a band in identity covariance
position, under a common change of all half-lengths. -/
theorem stationarity_identity (hD : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hcov : cov (band Q m r) = 1)
    (hstat : HasDerivAt (fun t : ℝ => iso (band Q m (fun x => r x + (t-b)))) 0 b) :
    avg Q (fun x => normSq x + m x ^ 2 + r x ^ 2) = (h : ℝ) + 3 := by
  let K := fun t : ℝ => band Q m (fun x => r x + (t-b))
  have hKb : K b = band Q m r := by simp [K]
  let D : Mat (h+1) := Matrix.of fun i j => ∫ x in Q, sliceSlope m r i j x
  have hd := hasDerivAt_integral_band_mul hD hb
  have htr := stationary_trace (K := K) (D := D)
    (by rw [hKb]; exact hK.vol_pos.ne') (by rw [hKb]; exact hcov)
    hstat (hasDerivAt_volume_band hD hb) (fun i j => (hd i j).2)
  have ht : D.trace = 2 * ∫ x in Q, normSq x + m x ^ 2 + r x ^ 2 := by
    simp only [D, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
    rw [← integral_finsetSum Finset.univ (f := fun i => sliceSlope m r i i)
      (fun i _ => (hd i i).1)]
    simp_rw [sum_sliceSlope, integral_const_mul]
  rw [ht] at htr
  rw [avg, div_eq_iff hD.body.vol_pos.ne']
  linarith

end Chord
end Segments
