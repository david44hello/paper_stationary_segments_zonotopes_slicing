-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.BoxEvidence
public import Segments.Box

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace Primary

open Chord Chord.Stats Real Subdivision
variable {h : ℕ} {Q : Set (Vec h)} {m r : Vec h → ℝ} {b c x y : ℝ}

/-- Any accepted rectangle containing this point rules out a non-strict comparison. -/
theorem leaf (hh : 2 ≤ h) (hp : Published.VarianceBound) (hd : Data Q m r b) (hb : 0 < b)
    (hK : Body (band Q m r)) (hi : cov (band Q m r) = 1)
    (hell : (cov Q-1).trace = 3*t Q r - avg Q (fun k => m k^2))
    (hx : 0 < x) (hz : z Q r = x^2) (hu : 0 < u Q r) (hue : u Q r = 1-x*y)
    (hs : 0 ≤ s Q m r) (hT : 0 ≤ 2*(y-u Q r*x))
    (hl : ∀ p ∈ Q, 1 - High.D ((h:ℝ)+1) ≤ R Q r p)
    (H : Cap.Matched Q (residual Q r (High.D ((h:ℝ)+1))) c)
    {q : Rect} (hq : q.Inside c y) (hr : q.Range) (htest : primary h q = true) :
    1 < u Q r * (cov Q).det := by
  obtain ⟨test,h₁,h₂,h₃,h₄⟩ := relevant hh hp hd hb hK hi hell hx hz hu hue hs hl H hq hr htest
  exact Box.strict_of_accept hh h₁ hd.body.cov_posDef h₄ h₃ rfl hT h₂
    (Box.q_bound hh hd.body (measurable_R hd) (R_bound hd) (mean hb hd) (horizontal hd hb hK hi)
      hx.le hz) test

/-- The rational test is sufficient throughout the rectangle, including its boundary.
The dimension parameter h is the dimension of the projection. -/
theorem verified_product (hp : Published.VarianceBound) (hh : 2 ≤ h) (hh' : h ≤ 58)
    (hv : verified h = true) : ProductAt h := by
  intro Q m r b hb hd hK hi hl hell hz
  let D := High.D ((h:ℝ)+1)
  have hD : 0 < D := by unfold D High.D; positivity
  have hlt : D < 1 := by
    unfold D High.D
    rw [div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) h]
  obtain ⟨c,H⟩ := match_cap hh hd hb hz hl hD
  obtain ⟨hu,hu',hs,hst⟩ := scaled_pos hd hb hK hi hz hD hlt hl
  obtain ⟨x,y,hx,_,hxz,hue⟩ := elementary_scale hu' hz
  have hxs := (residual_estimates hh hd hb hl hD).1
  rw [hxz] at hxs
  have hxd : x ≤ D := by nlinarith
  have ht := t_eq hd hb
  have ht₀ := hs.trans hst
  have hw := reciprocal hd hb hl hlt
  rw [hxz] at ht hw
  have hn₁ : 3 ≤ (h:ℝ)+1 := by exact_mod_cast (show 3 ≤ h+1 by omega)
  have hn₂ : (h:ℝ)+1 ≤ 59 := by exact_mod_cast (show h+1 ≤ 59 by omega)
  obtain ⟨hy,hy',ht'⟩ := scale_bound hn₁ hn₂ hx hxd hu' hue ht
    (Forward.W_nonneg hb hd) hw (forward hh hp hd hb hK hi hell).2
  have hT : 0 ≤ 2*(y-u Q r*x) := ht'.symm ▸ div_nonneg (by positivity) hx.le
  obtain ⟨q,hq,hr,hpass⟩ := covered hv (Ioc_subset_Icc_self H.param) ⟨hy,hy'⟩
  exact leaf hh hp hd hb hK hi hell hx hxz hu hue hs hT hl H hq hr hpass

end Primary

end Segments
