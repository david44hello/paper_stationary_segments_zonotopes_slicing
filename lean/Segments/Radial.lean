-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.RadialIntegral
public import Segments.PairScale
public import Segments.ChordStats

@[expose] public section
noncomputable section
namespace Segments
namespace Radial

set_option autoImplicit false
open Set MeasureTheory Metric

open Chord.Stats Chord.Forward

variable {h : ℕ} {Q : Set (Vec h)} {m r : Vec h → ℝ} {b₀ d D δ : ℝ}

/-- Integrate a ray estimate for the chord deficit with any integrable cost.
The multiplier is kept outside both averages, as in the one-ray estimate. -/
theorem chord_avg_le_of_ray (hd : Chord.Data Q m r b₀) (hh : 1 ≤ h)
    {b c : ℝ} {g : Vec h → ℝ} (hg : IntegrableOn g Q)
    (hray : ∀ θ ∈ sphere (0 : Vec h) 1, ∀ L : ℝ, 0 ≤ L → (∀ t ∈ Icc 0 L, t • θ ∈ Q) →
      (∫ t in Icc 0 L, t^(h-1) * ((b - R Q r (t • θ)) * m (t • θ)^2)) ≤
        c * ∫ t in Icc 0 L, t^(h-1) * g (t • θ)) :
    b * avg Q (fun x => m x^2) - s Q m r ≤ c * avg Q g := by
  have hm : IntegrableOn (fun x => b * m x^2) Q :=
    int_data hd (fun _ v _ => b * v^2) (by fun_prop)
  have hs : IntegrableOn (fun x => R Q r x * m x^2) Q :=
    int_data hd (fun _ v w => w / avg Q r * v^2) (by fun_prop)
  rw [s, ← avg_mul, ← avg_sub hm hs, ← avg_mul]
  refine avg_le_of_ray hh hd.body (hm.sub hs) (hg.const_mul c) ?_
  intro θ hθ L hL hin
  simp only [← sub_mul, mul_left_comm _ c, integral_const_mul]
  exact hray θ hθ L hL hin

/-- The normalized cost is integrable even for discontinuous boundary values of the chords. -/
theorem integrableOn_tailCost (hd : Chord.Data Q m r b₀) (d D δ : ℝ) :
    IntegrableOn (fun x => Pair.tailCost (h+1) δ ((R Q r x - d)/D)) Q := by
  refine int_data hd (fun _ _ w => Pair.tailCost (h+1) δ ((w / avg Q r - d)/D)) ?_
  exact (Pair.tailCost_continuous (Nat.succ_pos h) δ).comp (by fun_prop)

/-- Full matching in §5 integrated over Q. The lower bound is on the normalized
width itself, so it can be supplied directly by `Chord.Stats.range_lower`. -/
theorem chord_avg_le_full (hd : Chord.Data Q m r b₀) (hh : 1 ≤ h)
    (hp : 0 < avg Q r) (hD : 0 < D) (hδ : 0 < δ)
    (hpeak : δ ≤ ((R Q r 0 - d)/D) / (h + 3 : ℝ))
    (hmin : ∀ x ∈ Q, d ≤ R Q r x) :
    (d + D*δ) * avg Q (fun x => m x^2) - s Q m r ≤
      (avg Q r)^2 * (D*δ)^3 * avg Q (fun x => Pair.tailCost (h+1) δ ((R Q r x - d)/D)) := by
  have hd' : Chord.Data Q m r (d * avg Q r) :=
    { hd with width := fun x hx => (le_div_iff₀ hp).mp (hmin x hx) }
  refine chord_avg_le_of_ray hd hh (integrableOn_tailCost hd d D δ) ?_
  intro θ _ L hL hin
  exact Pair.chord_integral_le_full hd' hh hp hL hin hD hδ hpeak
    (by rw [mul_div_cancel_right₀ _ hp.ne'])

/-- The `hrad` input of `Pair.pairdone` in the positive-width setting of §5. -/
theorem hrad (hd : Chord.Data Q m r b₀) (hh : 2 ≤ h)
    (hb : 0 < b₀) (hD : 0 < D) (hδ : 0 < δ)
    (hpeak : δ ≤ ((R Q r 0 - d)/D) / (h + 3 : ℝ))
    (hmin : ∀ x ∈ Q, d ≤ R Q r x) :
    (d + D*δ) * avg Q (fun x => m x^2) - s Q m r ≤
      (avg Q r)^2 * (D*δ)^3 * avg Q (fun x => Pair.tailCost (h+1) δ ((R Q r x - d)/D)) :=
  chord_avg_le_full hd (by omega) (avg_r_pos hb hd) hD hδ hpeak hmin

end Radial
end Segments
