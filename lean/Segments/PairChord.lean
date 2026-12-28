-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PairRay
public import Segments.ChordDefs

@[expose] public section
noncomputable section
namespace Segments
namespace Pair

set_option autoImplicit false
open Set MeasureTheory Filter Topology

/-! Restriction of the shared chord hypotheses to an arbitrary ray. -/

variable {h : ℕ} {L p b₀ b e : ℝ} {Q₀ : Set (Vec h)} {r m : Vec h → ℝ} {θ : Vec h}

theorem chord_anti (H : Chord.Data Q₀ m r b₀) (hp : 0 < p)
    (hθ : ∀ t ∈ Icc 0 L, t • θ ∈ Q₀) :
    AntitoneOn (fun x => r (x • θ) / p) (Icc 0 L) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with h|h
  · exact h ▸ le_rfl
  have hy' := hx.1.trans_lt h
  let a := (1 + x/y) / 2
  let c := (1 - x/y) / 2
  have h₁ : 0 ≤ x/y := div_nonneg hx.1 hy'.le
  have h₂ : x/y ≤ 1 := (div_le_one hy').mpr h.le
  have ha : 0 ≤ a := by unfold a; linarith
  have hc : 0 ≤ c := by unfold c; linarith
  have hac : a + c = 1 := by unfold a c; ring
  have hcomb : a • (y • θ) + c • (-(y • θ)) = x • θ := by
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, smul_smul]
    congr 1
    unfold a c
    field_simp
    ring
  have hq := hθ y hy
  have hq' := (H.body.symm _).mp hq
  have hu := H.plus.2 hq hq' ha hc hac
  have hv := H.minus.2 hq hq' ha hc hac
  simp only [hcomb, H.even _ hq, smul_eq_mul] at hu hv
  apply div_le_div_of_nonneg_right _ hp.le
  linarith only [hu, hv, congrArg (fun z => z * r (y • θ)) hac]

theorem Ray.of_chord (H : Chord.Data Q₀ m r b₀) (hp : 0 < p) (hL : 0 ≤ L)
    (hθ : ∀ t ∈ Icc 0 L, t • θ ∈ Q₀) :
    Ray L p (fun t => r (t • θ) / p) (fun t => m (t • θ)) := by
  refine ⟨hp, chord_anti H hp hθ, ⟨convex_Icc _ _, ?_⟩, ⟨convex_Icc _ _, ?_⟩, ?_⟩
  · intro x hx y hy a c ha hc hac
    simpa only [smul_eq_mul, mul_div_cancel₀ _ hp.ne', add_smul, mul_smul] using!
      H.plus.2 (hθ x hx) (hθ y hy) ha hc hac
  · intro x hx y hy a c ha hc hac
    simpa only [smul_eq_mul, mul_div_cancel₀ _ hp.ne', add_smul, mul_smul] using!
      H.minus.2 (hθ x hx) (hθ y hy) ha hc hac
  · have hm := H.odd _ (hθ 0 (left_mem_Icc.mpr hL))
    simp only [zero_smul, neg_zero] at hm ⊢
    linarith

/-- The full radial inequality for the actual chord normalization R = r / p.
The ambient dimension is h+1, so the weight has exponent h−1. -/
theorem chord_integral_le (H : Chord.Data Q₀ m r b₀) (hh : 1 ≤ h) (hp : 0 < p)
    (hL : 0 ≤ L) (hθ : ∀ t ∈ Icc 0 L, t • θ ∈ Q₀) (he : 0 < e)
    (hB : b + B (h+1) e ≤ r 0 / p) (hmin : b - e ≤ b₀ / p) :
    (∫ x in Icc 0 L, x^(h-1) * ((b - r (x • θ)/p) * m (x • θ)^2)) ≤
      ∫ x in Icc 0 L, x^(h-1) * (p^2 * e^3 * kernel (h+1) ((b - r (x • θ)/p)/e)) := by
  have h₁ : b + B (h+1) e ≤ r ((0 : ℝ) • θ) / p := by simpa using hB
  have h₂ := hmin.trans (div_le_div_of_nonneg_right
    (H.width _ (hθ L (right_mem_Icc.mpr hL))) hp.le)
  simpa only [show h+1-2 = h-1 by omega] using
    (Ray.of_chord H hp hL hθ).integral_le (by omega : 2 ≤ h+1) he h₁ h₂

end Pair
end Segments
