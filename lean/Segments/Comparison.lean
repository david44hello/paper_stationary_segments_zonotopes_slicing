-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Residual
public import Segments.Forward
public import Segments.ThirdMoment
public import Segments.Reduction

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

open Filter Topology

namespace Chord

open Stats

/-- The positive-width-variance branch, after a linear normalization.
The dimension of the base is h, and the original dimension is h+1. -/
def ProductAt (h : ℕ) : Prop :=
  ∀ (Q : Set (Vec h)) (m r : Vec h → ℝ) (b : ℝ), 0 < b → Data Q m r b →
    Body (band Q m r) → cov (band Q m r) = 1 →
    (∀ x ∈ Q, 1 - High.D ((h:ℝ)+1) ≤ R Q r x) →
    (cov Q - 1).trace = 3 * t Q r - avg Q (fun x => m x^2) →
    0 < z Q r → 1 < u Q r * (cov Q).det

theorem vertical_of_product_at {h : ℕ} (hs : ProductAt h) : VerticalStrictAt h := by
  intro V b hc hv hsym hb hK hcov hstat hratio hnp
  obtain ⟨m,r,hd,hadd,_⟩ := exists_data V b hc hv hsym hb hK.full
  have hbk : addSegment V (vertical h) b = band (base V) m r := by
    simpa using hadd b hb.le
  have hv0 : addSegment V (vertical h) 0 = V := by
    ext x
    constructor
    · rintro ⟨v, hv, t, ht, rfl⟩
      have ht0 : t = 0 := by simpa using ht
      simpa [ht0] using hv
    · intro hx
      exact ⟨x,hx,0,by simp,by simp⟩
  have heq : (fun t => iso (band (base V) m (fun x => r x+(t-b)))) =ᶠ[𝓝 b]
      (fun t => iso (addSegment V (vertical h) t)) := by
    filter_upwards [lt_mem_nhds hb] with t ht
    exact congrArg iso (hadd t ht.le).symm
  have hstat' := hstat.congr_of_eventuallyEq heq
  rw [hbk] at hK hcov hratio hnp ⊢
  have hlow : ∀ x ∈ base V, 1 - High.D ((h:ℝ)+1) ≤ R (base V) r x := by
    apply range_lower hd hb hK
    rw [← hadd 0 le_rfl, hv0, High.D, show (h:ℝ)+1+6 = h+7 by ring]
    exact hratio
  apply strict_of_product hd hb hK hcov
  exact hs _ _ _ _ hb hd hK hcov hlow
    (ell_eq hd (stationarity_identity hd hb hK hcov hstat')) (z_pos hd hb hK hnp)

theorem vertical_of_product (hs : ∀ h : ℕ, 2 ≤ h → ProductAt h) : VerticalStrict :=
  fun {_} hh => vertical_of_product_at (hs _ hh)

namespace Stats

variable {h : ℕ} {Q : Set (Vec h)} {m r : Vec h → ℝ} {b : ℝ}

def loss (Q : Set (Vec h)) (m r : Vec h → ℝ) : ℝ :=
  avg Q (fun x => R Q r x * (4*r x^4/45 + 4*m x^2*r x^2/3))

theorem loss_nonneg (hd : Data Q m r b) (hb : 0 < b) : 0 ≤ loss Q m r := by
  apply average_nonneg hd.body
  intro x hx
  have hr := hb.trans_le (hd.width _ hx)
  have hp := Forward.avg_r_pos hb hd
  unfold R
  positivity

theorem forward (hh : 2 ≤ h) (hp : Published.VarianceBound)
    (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r)) (hi : cov (band Q m r) = 1)
    (hell : (cov Q - 1).trace = 3 * t Q r - avg Q (fun x => m x^2)) :
    let H := cov Q - 1
    let n := (h:ℝ)+1
    (H*H).trace + (2*t Q r-H.trace)^2 + 4*High.η n*t Q r^2 ≤ High.K n * W Q r ∧
    4*t Q r^2 ≤ n * (High.K n - n*High.μ n) * W Q r := by
  let n := (h:ℝ)+1
  have hn : 0 ≤ n := by unfold n; positivity
  have hw : 0 ≤ W Q r := Forward.W_nonneg hb hd
  have ha := loss_nonneg hd hb
  have hk := High.K_pos hn
  have htest := Forward.htest hh hb hd hK hi hp hell
  have htrace := Forward.trace_bound hh hb hd hK hi hp hell
  have hbound := conditional_trace_estimate (h := (h:ℝ)) (K := High.K n) (μ := High.μ n)
    (S := ((cov Q-1)*(cov Q-1)).trace) (ℓ := (cov Q-1).trace) (t := t Q r)
    hk.le hw ha (High.K_sub_bounds hn).1.ne' (by simpa using hk.ne') htest
  dsimp only
  constructor
  · simpa only [zero_div, zero_mul, mul_zero, add_zero, High.η, n] using hbound
  · exact htrace.trans (mul_le_mul_of_nonneg_right (sub_le_self _ ha) hw)

end Stats

/-- Section 4 on actual normalized chord data, with the variance theorem as input. -/
theorem product_high (hp : Published.VarianceBound) {h : ℕ} (hn : 59 ≤ h) : ProductAt h := by
  intro Q m r b hb hd hK hi hl hell hz
  have hh : 2 ≤ h := by omega
  have hn' : 60 ≤ (h:ℝ) + 1 := by exact_mod_cast (show 60 ≤ h + 1 by omega)
  have hD := High.D_bounds hn'
  have hC := hd.body.cov_posDef
  obtain ⟨hf, ht⟩ := forward hh hp hd hb hK hi hell
  obtain ⟨hz', h3⟩ := residual_estimates hh hd hb hl hD.1
  have hrev := reverse hh hp hd hb hK hi
  refine High.strict_of_third hn' hz ?_ (Spectral.trace_H_sq_nonneg hC) hC.det_pos
    (basic hd hb hK hi) (t_eq hd hb) hell (mean_mass hd hl) hf ht ?_
    (Spectral.trace_diff_sq_le hC) (Spectral.log_det_ge hC) hz' h3
    (third_lower hd hb hl hD.1) (reciprocal hd hb hl (by linarith [hD.2]))
  · apply average_nonneg hd.body
    intro x hx
    exact mul_nonneg (by linarith [hl x hx, hD.2]) (sq_nonneg _)
  · rw [add_sub_cancel_right]
    exact hrev

/-- Theorem 1.2 in dimensions at least 60, conditional only on the published variance bound. -/
theorem stationary_high (hp : Published.VarianceBound) {h : ℕ} (hn : 59 ≤ h) :
  ∀ (V : Set (Vec (h + 1))) (e : Vec (h + 1)) (b : ℝ),
    IsCompact V → Convex ℝ V → (∀ x, x ∈ V ↔ -x ∈ V) → normSq e = 1 → 0 < b →
    (interior (addSegment V e b)).Nonempty →
    HasDerivAt (fun t => iso (addSegment V e t)) 0 b →
    volume.real V ≤ 6 / ((h : ℝ) + 7) * volume.real (addSegment V e b) →
    ∀ B : Matrix (Fin h) (Fin (h+1)) ℝ, Projection e B →
      let K := addSegment V e b
      let Q := B.mulVec '' K
      (Prism K e → iso K = iso Q) ∧ (¬ Prism K e → iso K < iso Q) := by
  intro V e b hc hv hs he hb hi hd hr B hB
  exact ⟨fun hpr => Zono.iso_prism hpr hB, strict_of_vertical_at
    (vertical_of_product_at (product_high hp hn)) V e b hc hv hs he hb hi hd hr B hB⟩

/-- The general comparison reduces to dimensions three through fifty-nine. -/
theorem comparison_of_finite (hp : Published.VarianceBound)
    (low : ∀ h : ℕ, 2 ≤ h → h ≤ 58 → ProductAt h) : StationaryComparison := by
  apply stationaryComparison_of_verticalStrict
  apply vertical_of_product
  intro h hh
  rcases le_or_gt h 58 with hl | hl
  · exact low h hh hl
  · exact product_high hp (by omega)

end Chord

end Segments
