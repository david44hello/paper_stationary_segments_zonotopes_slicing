-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Comparison
public import Segments.CapMono

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace Chord.Stats

variable {h : ℕ} {Q : Set (Vec h)} {m r : Vec h → ℝ} {b δ c : ℝ}

theorem match_cap (hh : 2 ≤ h) (hd : Data Q m r b) (hb : 0 < b) (hz : 0 < z Q r)
    (hl : ∀ x ∈ Q, 1-δ ≤ R Q r x) (hp : 0 < δ) :
    ∃ c : ℝ, Cap.Matched Q (residual Q r δ) c := by
  have hf := residual_concave hd hb hp
  have hmid (x : Vec h) : (1/2:ℝ) • x + (1/2:ℝ) • (-x) = 0 := by simp
  have hpeak (x : Vec h) (hx : x ∈ Q) : residual Q r δ x ≤ residual Q r δ 0 := by
    have H := hf.2 hx ((hd.body.symm x).mp hx) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    rw [hmid, show residual Q r δ (-x) = residual Q r δ x by
      simp [residual, R, hd.even x hx], smul_eq_mul] at H
    linarith
  have h0 : (0 : Vec h) ∈ Q := by
    obtain ⟨x,hx⟩ := hd.body.full.mono interior_subset
    rw [← hmid x]
    exact hd.body.convex hx ((hd.body.symm x).mp hx) (by norm_num) (by norm_num) (by norm_num)
  have hm := residual_measurable hd δ
  have hn := residual_nonneg hl hp
  have ha := residual_mean hd hb δ
  refine Cap.exists_matched hh ⟨⟨hd.body, hm, hn, hpeak, ha, ?_⟩, ?_,
    berwald_avg_sub_one_sq_le hh hd.body hm hn hf ha⟩
  · intro M hM
    exact berwald_survival_concave hh hd.body hf ⟨0,h0,hM⟩
  · rw [residual_variance]
    positivity

theorem recover (hp : 0 < δ) (x : Vec h) :
    1-δ + δ * residual Q r δ x = R Q r x := by
  unfold residual
  field_simp
  ring

theorem matched_width (H : Cap.Matched Q (residual Q r δ) c) (hp : 0 < δ) :
    z Q r = δ^2 * Cap.v h c := by
  rw [H.variance, residual_variance]
  field_simp

theorem matched_reciprocal (H : Cap.Matched Q (residual Q r δ) c) (hp : 0 < δ)
    (hlt : δ < 1) : W Q r ≤ Cap.F h c (1-δ) δ (-1) - 1 := by
  have h := H.W_le (sub_pos.mpr hlt) hp.le
  simpa only [recover hp, W] using h

theorem matched_cube (hd : Data Q m r b) (hb : 0 < b)
    (H : Cap.Matched Q (residual Q r δ) c) (hp : 0 < δ) (hlt : δ < 1) :
    Cap.F h c (1-δ) δ 3 ≤ 1 + 3*z Q r + w Q r := by
  have h := H.F3_le (sub_nonneg.mpr hlt.le) hp.le
  simp_rw [recover hp] at h
  have he : (fun x => R Q r x ^ 3) = (fun x => 1 + 3*(R Q r x-1) +
      3*(R Q r x-1)^2 + 1*(R Q r x-1)^3) := by funext; ring
  rwa [he, cubic hd hb, one_mul] at h

theorem one_plus_lower (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hi : cov (band Q m r) = 1)
    (H : Cap.Matched Q (residual Q r δ) c) (hp : 0 < δ) (hlt : δ < 1)
    {a : ℝ} (ha : a*z Q r ≤ Cap.F h c (1-δ) δ 3 - 1) :
    s Q m r ≤ 1 - u Q r * (1+a*z Q r) := by
  have hh := matched_cube hd hb H hp hlt
  have hu : 0 ≤ u Q r := by unfold u; positivity
  linarith only [basic hd hb hK hi,
    mul_le_mul_of_nonneg_left (show 1+a*z Q r ≤ 1+3*z Q r+w Q r by linarith) hu]

end Chord.Stats
end Segments
