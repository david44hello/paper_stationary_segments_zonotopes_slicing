-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FourBody
public import Segments.FourShift
public import Segments.FourPlane

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

set_option autoImplicit false
namespace Four
open Chord Chord.Stats Subdivision Primary

variable {Q : Set (Vec 3)} {m r : Vec 3 → ℝ} {b c x y : ℝ} {p : Rect}

/-- The primary case in ambient dimension four adds the direct product test. -/
def basicTest (p : Rect) : Prop :=
  let a := profile 3 p
  a.admissible ∧ (a.impossible p.l p.m ∨ a.allowed p.l p.m ∧ FourProduct.Accept (a.box p.l p.m))

instance : Decidable (basicTest p) := by unfold basicTest; infer_instance

def traceCap : ℚ := 4*(Box.Data.K 4-4*(1-Box.Data.ratio 4))

def tracePass (p : Rect) (F : ℚ) := (traceCap-F)*(ends p).Wu < 4*(tl p)^2

instance {F : ℚ} : Decidable (tracePass p F) := by unfold tracePass; infer_instance

namespace Situation
variable (A : Situation Q m r b c x y)
include A

theorem basic_false (hi : p.Inside c y) (hr : p.Range) (h : basicTest p) : False := by
  have E := datum A.hd A.hb A.hl A.matchD A.hx A.hxz hi hr h.1
  have ok := h.2.resolve_left (prelim A.hd A.hb A.hK A.hi E A.hx A.hxz A.hu A.hue A.hs hi)
  have hr' := sound_box (by decide) A.hp A.hd A.hb A.hK A.hi A.ell A.hx A.hxz A.hu
    A.hue A.hs A.matchD E hi.2.1 hi.2.2 ((Band.cast_allowed _ _ _).mp ok.1)
  have hc := hr'.2
  rw [← Band.cast_box] at hc
  apply A.hdet.not_gt
  refine FourProduct.strict_of_accept (by decide) ?_ A.hd.body.cov_posDef hc.2 hc.1 rfl A.hT ?_
    (Box.q_bound (by decide) A.hd.body (measurable_R A.hd) (R_bound A.hd) (mean A.hb A.hd)
      (horizontal A.hd A.hb A.hK A.hi) A.hx.le A.hxz) ok.2
  · rw [Band.cast_box]
    change (profile 3 p).toReal.n - 1 = _
    rw [E.dim,add_sub_cancel_right]
  · rw [Band.cast_box]
    change 0 ≤ High.η (profile 3 p).toReal.n
    rw [E.dim]
    exact High.η_nonneg (by positivity)

variable (L : Limits p x (t Q r) (z Q r) (u Q r) (R Q r 0) (W Q r))
include L

theorem trace_false {F : ℚ} (hF : (F:ℝ) ≤ loss Q m r) (hf : F ≤ 3/2)
    (h : tracePass p F) : False := by
  have hu := Forward.W_nonneg A.hb A.hd
  have hf' : 0 ≤ traceCap-F := sub_nonneg.mpr (hf.trans (by
    norm_num [traceCap,Box.Data.K,Box.Data.ratio]))
  have hn : 0 ≤ (tl p:ℝ) := Rat.cast_nonneg.mpr (le_max_left _ _)
  have ht : (traceCap:ℝ) = 4*(High.K 4-4*High.μ 4) := by
    norm_num [traceCap,Box.Data.K,Box.Data.ratio,High.μ,High.K,High.q]
  have hh : 4*(tl p:ℝ)^2 ≤ ((traceCap:ℝ)-F)*(ends p).Wu := by
    have hh' : 0 ≤ (traceCap:ℝ)-F := by exact_mod_cast hf'
    rw [ht] at hh' ⊢
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn L.tlo _) (by norm_num)).trans
      (A.full.trans (mul_le_mul (sub_le_sub le_rfl hF) L.whi hu hh'))
  exact h.not_ge (by exact_mod_cast hh)

end Situation
end Four

end Segments
