-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.ThreeMidpoint
public import Segments.PlanarLoss
public import Segments.ThreeTest

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

set_option autoImplicit false

namespace Three

theorem loss_estimate : LossInput ThreeTest.lossData := by
  intro Q m r b c A H M E j g hz hj hj' hJ hg hgap
  have hsq : g^2 ≤ 2*Fstar (cov Q)-5/2*(1-(cov Q)⁻¹).trace^2 := by
    unfold ThreeTest.gap at hgap
    have hp : 0 < g := by linarith only [hg]
    have hn := Real.sqrt_pos.mp (hp.trans_le hgap)
    exact (pow_le_pow_left₀ hp.le hgap 2).trans_eq (Real.sq_sqrt hn.le)
  have h := PlanarLoss.threegain A hz hj hj' hJ hg hsq
  rw [show ThreeTest.loss j g = PlanarLoss.gain j g by rfl]
  linarith only [h]

/-- The only remaining computation in this dimension is the explicit
five-test subdivision of Section 7. -/
theorem product_of_tree (hp : Published.VarianceBound) (h : ThreeTest.verified = true) :
    Chord.ProductAt 2 :=
  product_of_verifier hp midpoint_estimates loss_estimate (ThreeTest.verifier h)

end Three

end Segments
