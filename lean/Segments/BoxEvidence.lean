-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.IntervalEvidence
public import Segments.Ends
public import Segments.Subdivision

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace Primary

open Chord Chord.Stats Real Subdivision
variable {h : ℕ} {Q : Set (Vec h)} {m r : Vec h → ℝ} {b c x y : ℝ}

def profile (h : ℕ) (q : Rect) : Band ℚ :=
  (Ends.make h q.a q.b).convert (h:ℚ) (Pair.Iq (h+1))

theorem datum (hd : Data Q m r b) (hb : 0 < b)
    (hl : ∀ p ∈ Q, 1 - High.D ((h:ℝ)+1) ≤ R Q r p)
    (H : Cap.Matched Q (residual Q r (High.D ((h:ℝ)+1))) c)
    (hx : 0 < x) (hz : z Q r = x^2)
    {q : Rect} (hi : q.Inside c y) (hr : q.Range) (hg : (profile h q).admissible) :
    Evidence h Q m r c x y (profile h q).toReal := by
  have hab : q.a ≤ q.b := by exact_mod_cast hi.1.1.trans hi.1.2
  have he := Ends.make_valid H.dim ⟨hr.1,hab.trans hr.2.1⟩ ⟨hr.1.trans hab,hr.2.1⟩
    H.param hi.1.1 hi.1.2
  have hc : (profile h q).toReal = (Ends.make h q.a q.b).toReal.convert (h:ℝ)
      (Pair.Iq (h+1) : ℝ) := by rw [profile, Band.cast_convert]; push_cast; rfl
  have hn : (profile h q).toReal.n = (h:ℝ)+1 := by rw [hc]; rfl
  rw [hc]
  refine Evidence.of_ends hd hb rfl hl H hx hz (Pair.integral_le_Iq (Nat.succ_pos h)) he ?_ ?_
  · rw [← hc]
    change 0 < ((profile h q).δ : ℝ)
    exact_mod_cast hg.1
  · rw [← hc, ← hn, High.D]
    simp only [Band.toReal]
    exact_mod_cast hg.2.2

theorem prelim {q : Rect} (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hi : cov (band Q m r) = 1)
    (E : Evidence h Q m r c x y (profile h q).toReal)
    (hx : 0 < x) (hz : z Q r = x^2) (hu : 0 < u Q r) (hue : u Q r = 1-x*y)
    (hs : 0 ≤ s Q m r) (hq : q.Inside c y) :
    ¬ (profile h q).impossible q.l q.m := by
  have hsub : u Q r*(1 + (profile h q).toReal.a*x^2) ≤ 1 := by
    rw [← hz]
    linarith only [basic hd hb hK hi, hs, mul_le_mul_of_nonneg_left E.hthird hu.le]
  intro hfail
  exact (band_limits hx E.ha E.xlo E.xl_le E.le_xu hq.2.1 hq.2.2 hu hue hsub).1
    ((Band.cast_impossible _ _ _).mp hfail)

theorem relevant (hh : 2 ≤ h) (hp : Published.VarianceBound) (hd : Data Q m r b) (hb : 0 < b)
    (hK : Body (band Q m r)) (hi : cov (band Q m r) = 1)
    (hell : (cov Q-1).trace = 3*t Q r - avg Q (fun k => m k^2))
    (hx : 0 < x) (hz : z Q r = x^2) (hu : 0 < u Q r) (hue : u Q r = 1-x*y)
    (hs : 0 ≤ s Q m r)
    (hl : ∀ p ∈ Q, 1 - High.D ((h:ℝ)+1) ≤ R Q r p)
    (H : Cap.Matched Q (residual Q r (High.D ((h:ℝ)+1))) c)
    {q : Rect} (hq : q.Inside c y) (hr : q.Range) (htest : Subdivision.primary h q = true) :
    let d := (profile h q).box q.l q.m
    d.Accept ∧ d.toReal.h = (h:ℝ) ∧ 0 ≤ d.toReal.η ∧ d.toReal.Encloses x y (u Q r) ∧
      Traceless.Inputs (cov Q) x y (u Q r) d.toReal.β d.toReal.e
        (d.toReal.β*y+u Q r*x*d.toReal.e) (2*(y-u Q r*x))
        d.toReal.η d.toReal.lam d.toReal.V := by
  have test : (profile h q).pass q.l q.m := of_decide_eq_true htest
  have E := datum hd hb hl H hx hz hq hr test.1
  have ok := test.2.resolve_left (prelim hd hb hK hi E hx hz hu hue hs hq)
  have hr' := sound_box hh hp hd hb hK hi hell hx hz hu hue hs H E
    hq.2.1 hq.2.2 ((Band.cast_allowed _ _ _).mp ok.1)
  refine ⟨ok.2, ?_⟩
  rw [Band.cast_box]
  refine ⟨?_,?_,hr'.2⟩
  · change (profile h q).toReal.n - 1 = _
    rw [E.dim, add_sub_cancel_right]
  · change 0 ≤ High.η (profile h q).toReal.n
    rw [E.dim]
    exact High.η_nonneg (by positivity)

end Primary
end Segments
