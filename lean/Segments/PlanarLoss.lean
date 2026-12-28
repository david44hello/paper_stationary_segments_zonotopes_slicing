-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PlanarLossWhiten
public import Segments.Three

@[expose] public section
noncomputable section
namespace Segments
namespace PlanarLoss

set_option autoImplicit false
open MeasureTheory Set

open Chord.Stats

/-! Application to the three-dimensional comparison. The analytic loss
uses only the normalized chord hypotheses. The matched cap and midpoint
estimates can be supplied independently in Three.product_of_verifier. -/

variable {Q : Set Plane} {m r : Plane → ℝ} {b j₀ g₀ : ℝ}

/-- Section 7, (threegain). The gap hypothesis is squared to avoid square
roots in applications. The left side is I(j₀,g₀) in the paper. -/
theorem threegain (A : Three.Normalized Q m r b) (hz : z Q r ≤ 7/80)
    (hj₀ : 1/5 ≤ j₀) (hjj : j₀ ≤ (1-(cov Q)⁻¹).trace) (hj : (1-(cov Q)⁻¹).trace ≤ 8/25)
    (hg₀ : 1/4 ≤ g₀)
    (hgg : g₀^2 ≤ 2*Three.Fstar (cov Q) - 5/2*(1-(cov Q)⁻¹).trace^2) :
    gain j₀ g₀ ≤ 2*z Q r - Three.Fstar (cov Q) :=
  chord_gain A.hd A.hb A.body A.iso A.lower hz hj₀ hjj hj hg₀ hgg

/-- The same result in the interface used by Three.Verifier. -/
def lossData : Three.LossData := fun Q _ r _ _ =>
  ∀ {j₀ g₀ : ℝ}, z Q r ≤ 7/80 → 1/5 ≤ j₀ → j₀ ≤ (1-(cov Q)⁻¹).trace →
    (1-(cov Q)⁻¹).trace ≤ 8/25 → 1/4 ≤ g₀ →
    g₀^2 ≤ 2*Three.Fstar (cov Q) - 5/2*(1-(cov Q)⁻¹).trace^2 →
    gain j₀ g₀ ≤ 2*z Q r - Three.Fstar (cov Q)

/-- Use as the loss argument to Three.product_of_verifier. -/
theorem lossInput : Three.LossInput lossData := by
  intro Q m r b c A _ _ _ j₀ g₀
  exact threegain A

end PlanarLoss
end Segments
