-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FourExtra
public import Segments.FourLine
public import Segments.FourCover
public import Segments.AxisValues

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

set_option autoImplicit false
namespace Four
open Chord Chord.Stats Subdivision Primary

variable {Q : Set (Vec 3)} {m r : Vec 3 → ℝ} {b c x y : ℝ} {p : Rect}

/-- The integer rounding of the least of the seventeen directional bounds. -/
def axisValue (z ρ : ℚ) : ℚ := (Axis.Calc.rounded z ρ:ℚ)/10^11

def peakTest (p : Rect) (l h : ℚ) : Bool :=
  decide (1 ≤ l) && decide (extra axisValue p h
    (FourLine.A p.a p.b l) (FourLine.slope p.a p.b l) (FourLine.F p.a p.b l (ul p) (uu p)))

def pass (p : Rect) : Bool :=
  decide (basicTest p) ||
    (decide (p.b-p.a ≤ 1/32 ∧ p.m-p.l ≤ 1/8) &&
      (decide (tu p < tl p) || decide (tracePass p 0) ||
        (decide (tu p < 1) && peaks (peakTest p) (pl p))))

def verified : Bool := tree pass direction 42 start

namespace Situation
variable (A : Situation Q m r b c x y)
include A

theorem peak_false (hi : p.Inside c y) (hr : p.Range)
    (L : Limits p x (t Q r) (z Q r) (u Q r) (R Q r 0) (W Q r))
    {l h : ℚ} (hp : R Q r 0 ∈ Icc (l:ℝ) (h:ℝ)) (ht : peakTest p l h = true) : False := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ht
  have hl : 1 ≤ (l:ℝ) := by exact_mod_cast (of_decide_eq_true h₁ : 1 ≤ l)
  have hpos := zero_lt_one.trans_le (hl.trans (hp.1.trans hp.2))
  have he (i : Fin 3) : Spectral.q A.hd.body.cov_posDef i ≤ (axisValue (zu p) h:ℝ) := by
    have hlow := A.hl
    simp only [Nat.cast_ofNat] at hlow
    rw [axisValue,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]
    exact Axis.eigenvalue_rounded A.hd A.hb A.hK A.hi hlow L.zhi hp.2 i
  obtain ⟨hell,hf,hF,hF'⟩ := FourLine.sound A.hd A.hb A.hK A.hi A.ell A.hm hl hp.1
    hr.1 hi.1.1 hi.1.2 hr.2.1 L.unn L.ulo L.uhi A.ht A.t_lt
  exact A.extra_false L hpos hp.2 he hell hf hF hF' (of_decide_eq_true h₂)

theorem impossible (hi : p.Inside c y) (hr : p.Range) (h : pass p = true) : False := by
  rcases Bool.or_eq_true_iff.mp h with hbasic | hrest
  · exact A.basic_false hi hr (of_decide_eq_true hbasic)
  have L := A.limits hi hr
  have hh := (Bool.and_eq_true_iff.mp hrest).2
  rcases Bool.or_eq_true_iff.mp hh with ha | hp
  · rcases Bool.or_eq_true_iff.mp ha with hbad | htr
    · have ht : tl p ≤ tu p := Rat.cast_le.mp (L.tlo.trans L.thi)
      exact (of_decide_eq_true hbad : tu p < tl p).not_ge ht
    · exact A.trace_false L (F := 0) (by simpa using loss_nonneg A.hd A.hb)
        (by norm_num) (of_decide_eq_true htr)
  obtain ⟨l,h,hp',hpass⟩ := peaks_cover L.peak (Bool.and_eq_true_iff.mp hp).2
  exact A.peak_false hi hr L hp' hpass

end Situation

/-- Section 9. The verification includes both the outer subdivision
and every nested peak test. -/
theorem product_of_tree (hp : Published.VarianceBound) (hv : verified = true) :
    ProductAt 3 := by
  intro Q m r b hb hd hK hi hl hell hz
  let h : ℕ := 3
  have hh : 2 ≤ h := by decide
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
  obtain ⟨p,hp',hr,hpass⟩ := covered (pass := pass) (dir := direction) (k := 42) hv
    (Ioc_subset_Icc_self H.param) ⟨hy,hy'⟩
  have hm : Cap.Matched Q (residual Q r Peak.D) c := by rw [← D_eq]; exact H
  by_contra! hdet
  have A : Situation Q m r b c x y :=
    ⟨hp,hb,hd,hK,hi,hl,hell,hz,hm,hu,hs,ht₀,hx,hxz,hue,hT,hdet⟩
  exact A.impossible hp' hr hpass

end Four

end Segments
