-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.TailContact
public import Segments.TailSharp

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false
open Set MeasureTheory
namespace Cap

/-! Section 3, Lemma 3.1. The cap is specified by its
parameter and the equality of the centered second moments. -/

variable {h : ℕ} {c r M : ℝ} {G : ℝ → ℝ}
    {Q : Set (Vec h)} {f : Vec h → ℝ}

/-- Matched survival comparison on the short interval. -/
theorem TailLaw.survival_bound (H : TailLaw h G M (v h c)) (hh : 2 ≤ h)
    (hc : c ∈ Ioc 0 1) (hr : r ∈ Icc (0 : ℝ) (1 / 3)) :
    (1 - m h c * r) ^ h ≤ G r := by
  have hm := tail_m_pos h hc
  have hmr : m h c * r ≤ 1 :=
    (mul_le_of_le_one_left hr.1 (tail_m_le_one h hc)).trans (by linarith only [hr.2])
  rcases le_or_gt 1 (G r) with hge | hlt
  · exact (pow_le_one₀ (sub_nonneg.mpr hmr)
      (sub_le_self _ (mul_nonneg hm.le hr.1))).trans hge
  have hr' : r ∈ Ioo 0 M := by
    refine ⟨lt_of_le_of_ne hr.1 ?_, by linarith only [H.one_le_peak, hr.2]⟩
    rintro rfl
    exact hlt.ne H.zero
  obtain ⟨t, a, ht, ha, har, eq, hM, henv⟩ := H.support hh hr' hlt
  have ha' : a < 1 := by linarith only [har, hr.2]
  have hc' : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1.le, hc.2⟩
  have hmb : m h c ∈ Icc 0 (m h 1) :=
    ⟨hm.le, (tail_m_strictMono h).monotoneOn hc' (right_mem_Icc.mpr zero_le_one) hc.2⟩
  have hv : (1 - a) ^ 2 * tailV h (t * (1 - a)) ≤ tailV h (m h c) := by
    rw [tailV_m h hc']
    exact H.envelope_variance ht ha ha' hM henv
  have contact := tail_contact (h := h) hmb ht ha har hr.2
    (H.envelope_mean ht ha hM henv) hmr (tailV_strictMono hh) (tailV_ratio h) hv
  rw [eq]
  linarith only [contact]

/-- The tail inequality, using the variance in `Segments.Defs`. -/
theorem tail_of_variance (hh : 2 ≤ h) (hQ : Body Q) (hf : Measurable f)
    (hn : ∀ x ∈ Q, 0 ≤ f x) (hp : ∀ x ∈ Q, f x ≤ f 0) (ha : avg Q f = 1)
    (hg : ConcaveOn ℝ (Icc 0 (f 0)) (fun x => S Q f x ^ ((h : ℝ)⁻¹)))
    (hc : c ∈ Ioc 0 1) (hv : v h c = variance Q f)
    (hr : r ∈ Icc (0 : ℝ) (1 / 3)) :
    volume.real {x ∈ Q | f x ≤ r} / volume.real Q ≤ 1 - (1 - m h c * r) ^ h := by
  have H := tail_law hQ hf hn hp ha hg
  rw [← hv] at H
  have hr' : r ∈ Ico 0 (f 0) := ⟨hr.1, by linarith only [H.one_le_peak, hr.2]⟩
  exact (tail_sublevel hQ hf hh H hr').trans
    (sub_le_sub_left (H.survival_bound hh hc hr) _)

/-- Lemma 3.1 with the fields of the matched cap supplied explicitly.
The root hypothesis need only be instantiated at the peak. For matched
data `H` and a level `hr`, apply

```
tail_inequality H.dim H.data.body H.data.meas H.data.nonneg H.data.peak
  H.data.mean (H.data.root _ le_rfl) H.param H.variance hr
```
-/
theorem tail_inequality (hh : 2 ≤ h) (hQ : Body Q) (hf : Measurable f)
    (hn : ∀ x ∈ Q, 0 ≤ f x) (hp : ∀ x ∈ Q, f x ≤ f 0) (ha : avg Q f = 1)
    (hg : ConcaveOn ℝ (Icc 0 (f 0)) (fun x => S Q f x ^ ((h : ℝ)⁻¹)))
    (hc : c ∈ Ioc 0 1) (hv : v h c = avg Q (fun x => (f x - 1) ^ 2))
    (hr : r ∈ Icc (0 : ℝ) (1 / 3)) :
    volume.real {x ∈ Q | f x ≤ r} / volume.real Q ≤ 1 - (1 - m h c * r) ^ h :=
  tail_of_variance hh hQ hf hn hp ha hg hc
    (hv.trans (tail_centered_variance hQ hf hn hp ha)) hr

/-- For a concave chord, Berwald supplies the survival-root hypothesis. -/
theorem tail_of_concave (hh : 2 ≤ h) (hQ : Body Q) (hf : Measurable f)
    (hn : ∀ x ∈ Q, 0 ≤ f x) (hp : ∀ x ∈ Q, f x ≤ f 0) (ha : avg Q f = 1)
    (hg : ConcaveOn ℝ Q f)
    (hc : c ∈ Ioc 0 1) (hv : v h c = avg Q (fun x => (f x - 1) ^ 2))
    (hr : r ∈ Icc (0 : ℝ) (1 / 3)) :
    volume.real {x ∈ Q | f x ≤ r} / volume.real Q ≤ 1 - (1 - m h c * r) ^ h := by
  obtain ⟨x, hx⟩ := hQ.full
  have hx' := interior_subset hx
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hz := hQ.convex hx' ((hQ.symm x).mp hx') half half (by norm_num)
  rw [smul_neg, add_neg_cancel] at hz
  exact tail_inequality hh hQ hf hn hp ha
    (berwald_survival_concave hh hQ hg ⟨0, hz, le_rfl⟩) hc hv hr

end Cap
end Segments
