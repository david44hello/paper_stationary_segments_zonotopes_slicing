-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section
namespace Segments

set_option autoImplicit false

namespace Hermite

-- Repeated Rolle theorem and the exact quadratic Hermite remainder.
open Set

section Rolle

variable {l r x y t : ℝ} {f f₁ f₂ f₃ : ℝ → ℝ}

private theorem rolle (hd : ∀ w ∈ Icc l r, HasDerivAt f (f₁ w) w)
    (hl : l ≤ x) (hxy : x < y) (hr : y ≤ r) (hx : f x = 0) (hy : f y = 0) :
    ∃ w ∈ Ioo x y, f₁ w = 0 := by
  have hsub := Icc_subset_Icc hl hr
  exact exists_hasDerivAt_eq_zero hxy
    (fun w hw => (hd w (hsub hw)).continuousAt.continuousWithinAt) (hx.trans hy.symm)
    (fun w hw => hd w (hsub (Ioo_subset_Icc_self hw)))

private theorem rolle_three_roots (hd : ∀ w ∈ Icc l r, HasDerivAt f (f₁ w) w)
    (hd₁ : ∀ w ∈ Icc l r, HasDerivAt f₁ (f₂ w) w)
    (hl : l ≤ x) (hxt : x < t) (hty : t < y) (hr : y ≤ r)
    (hx : f x = 0) (ht : f t = 0) (hy : f y = 0) :
    ∃ w ∈ Ioo l r, f₂ w = 0 := by
  obtain ⟨u, hu, hu₀⟩ := rolle hd hl hxt (hty.le.trans hr) hx ht
  obtain ⟨v, hv, hv₀⟩ := rolle hd (hl.trans hxt.le) hty hr ht hy
  have hlu := hl.trans_lt hu.1
  have hvr := hv.2.trans_le hr
  obtain ⟨w, hw, hw₀⟩ := rolle hd₁ hlu.le (hu.2.trans hv.1) hvr.le hu₀ hv₀
  exact ⟨w, ⟨hlu.trans hw.1, hw.2.trans hvr⟩, hw₀⟩

/-- Three distinct roots, one double, give a root of the third derivative.
The double root may be the first or second of the three. -/
private theorem rolle_double_root (hd : ∀ w ∈ Icc l r, HasDerivAt f (f₁ w) w)
    (hd₁ : ∀ w ∈ Icc l r, HasDerivAt f₁ (f₂ w) w)
    (hd₂ : ∀ w ∈ Icc l r, HasDerivAt f₂ (f₃ w) w)
    (ht : t ∈ Ico l r) (hx : x ∈ Ico l r) (hne : x ≠ t)
    (hft : f t = 0) (hdt : f₁ t = 0) (hfx : f x = 0) (hfr : f r = 0) :
    ∃ w ∈ Ioo l r, f₃ w = 0 := by
  rcases lt_or_gt_of_ne hne with hxt | htx
  · obtain ⟨u, hu, hu₀⟩ := rolle hd hx.1 hxt ht.2.le hfx hft
    obtain ⟨v, hv, hv₀⟩ := rolle hd ht.1 ht.2 le_rfl hft hfr
    exact rolle_three_roots hd₁ hd₂ (hx.1.trans hu.1.le) hu.2 hv.1 hv.2.le hu₀ hdt hv₀
  · obtain ⟨u, hu, hu₀⟩ := rolle hd ht.1 htx hx.2.le hft hfx
    obtain ⟨v, hv, hv₀⟩ := rolle hd hx.1 hx.2 le_rfl hfx hfr
    exact rolle_three_roots hd₁ hd₂ ht.1 hu.1 (hu.2.trans hv.1) hv.2.le hdt hu₀ hv₀

end Rolle

/-- The quadratic with prescribed value and slope at t and leading coefficient A. -/
def quadratic (v d A t x : ℝ) : ℝ := v + d * (x - t) + A * (x - t) ^ 2

theorem quadratic_at_node (v d A t : ℝ) : quadratic v d A t t = v := by
  simp [quadratic]

theorem hasDerivAt_quadratic (v d A t x : ℝ) :
    HasDerivAt (quadratic v d A t) (d + 2 * A * (x - t)) x := by
  have hi := (hasDerivAt_id' x).sub_const t
  convert ((hi.const_mul d).const_add v).add ((hi.fun_pow 2).const_mul A) using 1
  · rfl
  norm_num
  ring

theorem deriv_quadratic_at_node (v d A t : ℝ) :
    deriv (quadratic v d A t) t = d := by
  simpa using (hasDerivAt_quadratic v d A t t).deriv

/-- Hermite's remainder formula for a double node t and a simple node r.
It includes both nodes themselves, where the error vanishes. -/
theorem quadratic_remainder {l r x t A : ℝ} {f f₁ f₂ f₃ : ℝ → ℝ}
    (hd : ∀ w ∈ Icc l r, HasDerivAt f (f₁ w) w)
    (hd₁ : ∀ w ∈ Icc l r, HasDerivAt f₁ (f₂ w) w)
    (hd₂ : ∀ w ∈ Icc l r, HasDerivAt f₂ (f₃ w) w)
    (ht : t ∈ Ico l r) (hx : x ∈ Icc l r)
    (hA : quadratic (f t) (f₁ t) A t r = f r) :
    ∃ w ∈ Ioo l r, f x - quadratic (f t) (f₁ t) A t x =
      (x - t) ^ 2 * (x - r) * f₃ w / 6 := by
  have hlr := ht.1.trans_lt ht.2
  by_cases hxr : x = r
  · subst x
    obtain ⟨w, hw⟩ := exists_between hlr
    exact ⟨w, hw, by simp [hA]⟩
  by_cases hxt : x = t
  · subst x
    obtain ⟨w, hw⟩ := exists_between hlr
    exact ⟨w, hw, by simp [quadratic_at_node]⟩
  let Q := quadratic (f t) (f₁ t) A t
  let k := (f x - Q x) / ((x - t) ^ 2 * (x - r))
  have hk : k * ((x - t) ^ 2 * (x - r)) = f x - Q x :=
    div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hxt)) (sub_ne_zero.mpr hxr))
  -- Expand the cubic correction in powers about t before differentiating.
  let c := A + k * (t - r)
  let P := fun w => quadratic (f t) (f₁ t) c t w + k * (w - t) ^ 3
  let P₁ := fun w => f₁ t + 2 * c * (w - t) + 3 * k * (w - t) ^ 2
  let P₂ := fun w => 2 * c + 6 * k * (w - t)
  have hP (w : ℝ) : P w = Q w + k * ((w - t) ^ 2 * (w - r)) := by
    dsimp [P, c, Q, quadratic]
    ring
  have h₀ (w : ℝ) : HasDerivAt P (P₁ w) w := by
    have hi := (hasDerivAt_id' w).sub_const t
    convert (hasDerivAt_quadratic (f t) (f₁ t) c t w).add
      ((hi.fun_pow 3).const_mul k) using 1
    norm_num [P₁]
    ring
  have h₁ (w : ℝ) : HasDerivAt P₁ (P₂ w) w := by
    have hi := (hasDerivAt_id' w).sub_const t
    convert ((hi.const_mul (2 * c)).const_add (f₁ t)).add
      ((hi.fun_pow 2).const_mul (3 * k)) using 1
    norm_num [P₂]
    ring
  have h₂ (w : ℝ) : HasDerivAt P₂ (6 * k) w := by
    simpa [P₂] using (((hasDerivAt_id' w).sub_const t).const_mul (6 * k)).const_add (2 * c)
  obtain ⟨w, hw, hw₀⟩ := rolle_double_root
    (f := fun w => f w - P w) (f₁ := fun w => f₁ w - P₁ w)
    (f₂ := fun w => f₂ w - P₂ w) (f₃ := fun w => f₃ w - 6 * k)
    (fun w hw => (hd w hw).sub (h₀ w)) (fun w hw => (hd₁ w hw).sub (h₁ w))
    (fun w hw => (hd₂ w hw).sub (h₂ w)) ht ⟨hx.1, lt_of_le_of_ne hx.2 hxr⟩ hxt
    (by simp [P, quadratic_at_node]) (by simp [P₁])
    (by rw [hP, hk]; ring) (by simp [hP, Q, hA])
  refine ⟨w, hw, ?_⟩
  change f x - Q x = _
  rw [← hk, sub_eq_zero.mp hw₀]
  ring

end Hermite
end Segments
