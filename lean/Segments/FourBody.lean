-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FourTile
public import Segments.CapUpper
public import Segments.FourEigen
public import Segments.FourProduct

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

set_option autoImplicit false
namespace Four
open Chord Chord.Stats Subdivision Primary

variable {Q : Set (Vec 3)} {m r : Vec 3 → ℝ} {b c x y : ℝ} {p : Rect}

theorem D_eq : High.D ((↑(3:ℕ):ℝ)+1) = Peak.D := by norm_num [Peak.D,High.D]

/-- One fixed body in the contradiction argument. The same cap, peak, and
geometric parameters are used by both the primary and additional tests. -/
structure Situation (Q : Set (Vec 3)) (m r : Vec 3 → ℝ) (b c x y : ℝ) : Prop where
  hp : Published.VarianceBound
  hb : 0 < b
  hd : Data Q m r b
  hK : Body (band Q m r)
  hi : cov (band Q m r) = 1
  hl : ∀ k ∈ Q, 1 - High.D ((↑(3:ℕ):ℝ)+1) ≤ R Q r k
  ell : (cov Q-1).trace = 3*t Q r - avg Q (fun k => m k^2)
  hz : 0 < z Q r
  hm : Cap.Matched Q (residual Q r Peak.D) c
  hu : 0 < u Q r
  hs : 0 ≤ s Q m r
  ht : 0 ≤ t Q r
  hx : 0 < x
  hxz : z Q r = x^2
  hue : u Q r = 1-x*y
  hT : 0 ≤ 2*(y-u Q r*x)
  hdet : u Q r*(cov Q).det ≤ 1

namespace Situation
variable (A : Situation Q m r b c x y)
include A

theorem matchD : Cap.Matched Q (residual Q r (High.D ((↑(3:ℕ):ℝ)+1))) c := by
  rw [D_eq]; exact A.hm

theorem t_lt : t Q r < 1 := by
  rw [t_eq A.hd A.hb]
  exact sub_lt_self _ (mul_pos A.hu (add_pos zero_lt_one A.hz))

theorem rev : ((1-(cov Q)⁻¹)*(1-(cov Q)⁻¹)).trace +
    High.η 3 * j (cov Q) ^ 2 ≤ High.K 3 * z Q r := by
  have hs := Chord.Stats.reverse (by decide) A.hp A.hd A.hb A.hK A.hi
  norm_num only [Nat.cast_ofNat] at hs
  exact hs

theorem full :
    4*t Q r^2 ≤ (4*(High.K 4-4*High.μ 4)-loss Q m r)*W Q r := by
  have hs := Forward.trace_bound (by decide) A.hb A.hd A.hK A.hi A.hp A.ell
  rw [show (↑(3:ℕ):ℝ)+1 = 4 by norm_num] at hs
  exact hs

theorem limits (hi : p.Inside c y) (hr : p.Range) :
    Limits p x (t Q r) (z Q r) (u Q r) (R Q r 0) (W Q r) := by
  have hab : p.a ≤ p.b := by exact_mod_cast hi.1.1.trans hi.1.2
  have he : (ends p).toReal.Valid 3 c := Ends.make_valid (by decide)
    ⟨hr.1,hab.trans hr.2.1⟩ ⟨hr.1.trans hab,hr.2.1⟩ A.hm.param hi.1.1 hi.1.2
  have hv := variance_bounds A.hm.param hi hr (matched_width A.hm Peak.D_pos)
  have hxe : x = High.D ((↑(3:ℕ):ℝ)+1)*Real.sqrt (Cap.v 3 c) := by
    have hz := matched_width A.matchD (by rw [D_eq]; exact Peak.D_pos)
    rw [A.hxz] at hz
    rw [D_eq] at hz ⊢
    simpa [Real.sqrt_sq A.hx.le,Real.sqrt_mul (sq_nonneg Peak.D),
      Real.sqrt_sq Peak.D_pos.le] using congrArg Real.sqrt hz
  have ht := t_eq A.hd A.hb
  have hxu := hxe.le.trans he.xu_ge
  obtain ⟨hl,hu⟩ := t_bounds hi hr he.xl_nonneg (he.xl_le.trans hxe.ge) hxu hv ht A.hue A.ht A.t_lt.le
  obtain ⟨hl',hu',hn⟩ := u_bounds hv ht A.hu hl hu
  refine ⟨hxu,hv.2.2,hl,hu,hl',hu',hn,?_,?_⟩
  · have heq := recover (Q := Q) (r := r) Peak.D_pos 0
    have h₁ : ((ends p).peak:ℝ) ≤ residual Q r Peak.D 0 := he.peak_le.trans A.hm.peak
    have h₂ := Cap.Profile.peak_upper A.hm.data.toProfile (by decide)
    norm_num only [Nat.cast_ofNat] at h₂
    rw [← heq,pl]
    push_cast
    unfold Peak.D at *
    constructor <;> linarith only [h₁,h₂]
  · refine (matched_reciprocal A.matchD (by rw [D_eq]; exact Peak.D_pos)
      (by rw [D_eq]; exact Peak.D_lt_one)).trans he.inv_hi

end Situation

end Four

end Segments
