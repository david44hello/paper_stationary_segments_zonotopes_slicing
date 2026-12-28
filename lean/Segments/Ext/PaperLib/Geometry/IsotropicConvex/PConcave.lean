-- Taken from https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module PaperLib.Geometry.IsotropicConvex.PConcave. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import Segments.Ext.TauCeti.Analysis.Convex.LogConcave

/-!
# Coordinate-Free Theory of $\alpha$-Concave Functions

Coordinate-free theory of $\alpha$-concave functions ($\alpha > 0$) on real vector spaces,
topological vector spaces, finite-dimensional normed spaces, and $[0, \infty)$, bridging directly
to `ConcaveOn` and `TauCeti.LogConcave`.

A function $f \colon E \to \mathbb{R}$ is *$\alpha$-concave on $s \subseteq E$*
(`Convex.IsAlphaConcaveOn α s f`) if $0 < \alpha$, $f \ge 0$ on $s$, and $x \mapsto f(x)^\alpha$
is concave on $s \cap \mathrm{supp}(f)$. Bundling $0 < \alpha$ avoids degenerate totalized values
at $\alpha \le 0$ and cleanly separates power-concavity from `TauCeti.LogConcave`. Global
$\alpha$-concavity (`Convex.IsAlphaConcave α f`) is $s = \mathrm{univ}$, and
`Convex.isAlphaConcave_indicator_iff` equates `IsAlphaConcave α (s.indicator f)` with
`IsAlphaConcaveOn α s f` unconditionally.

## Main declarations

- `Convex.IsAlphaConcaveOn`, `Convex.IsAlphaConcave`, `Convex.isAlphaConcaveOn_iff`,
  `Convex.isAlphaConcave_iff`, `Convex.isAlphaConcave_indicator_iff`,
  `Convex.isAlphaConcaveOn_of_concaveOn`, `Convex.isAlphaConcave_of_concaveOn_subset`.
- `Convex.IsAlphaConcaveOn.mono_alpha`, `Convex.IsAlphaConcave.logConcave`,
  `Convex.IsAlphaConcaveOn.logConcave_indicator`, `Convex.IsAlphaConcave.apply_le_zero_of_even`.
- `Convex.IsAlphaConcave.convex_tsupport`, `Convex.IsAlphaConcave.concaveOn_tsupport`,
  `Convex.IsAlphaConcave.interior_tsupport_eq_support`,
  `Convex.IsAlphaConcaveOn.continuousOn_interior_inter_support`.
- `Convex.IsAlphaConcaveOn.monotoneOn_Ici_of_forall_pos`,
  `Convex.IsAlphaConcaveOn.bddAbove_support_inter_Ici_of_integrableOn`,
  `Convex.IsAlphaConcaveOn.eq_zero_of_gt_sSup`, `Convex.IsAlphaConcaveOn.pos_of_mem_Ico_sSup`,
  `Convex.IsAlphaConcaveOn.concaveOn_Icc_sSup`, `Convex.IsAlphaConcaveOn.continuousOn_Ioo_sSup`,
  `Convex.IsAlphaConcaveOn.exists_bound_on_Ici_of_integrableOn`,
  `Convex.IsAlphaConcaveOn.integrableOn_Ioi_rpow_mul`.
- `Convex.isAlphaConcaveOn_rpow_inv`, `Convex.isAlphaConcaveOn_max_zero_rpow`,
  `Convex.isAlphaConcave_indicator_Icc_cone`, `Convex.isAlphaConcaveOn_Ici_max_sub_div`,
  `Convex.isAlphaConcave_indicator_gauge_cone`, `Convex.isAlphaConcave_max_sub_gauge_cone`.
- `Convex.isAlphaConcave_max_one_sub_abs_rpow`, `Convex.isAlphaConcave_indicator_Icc_zero_one`,
  `Convex.not_isAlphaConcave_sq`, `Convex.not_isAlphaConcave_exp_neg`,
  `Convex.logConcave_exp_neg_not_isAlphaConcave`, `Convex.not_isAlphaConcaveOn_zero_const_one`,
  `Convex.isAlphaConcave_half_not_one_sq_tent`.
-/

public section

open Filter _root_.MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Convex

section Core

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- A function `f : E → ℝ` is **$\alpha$-concave on `s`** if `0 < α`, `f ≥ 0` on `s`, and
`x ↦ (f x) ^ α` is concave on `s ∩ Function.support f`. -/
def IsAlphaConcaveOn (α : ℝ) (s : Set E) (f : E → ℝ) : Prop :=
  0 < α ∧ (∀ x ∈ s, 0 ≤ f x) ∧ ConcaveOn ℝ (s ∩ Function.support f) (fun x ↦ (f x) ^ α)

/-- Pointwise characterization of `Convex.IsAlphaConcaveOn` on an arbitrary set `s`. -/
theorem isAlphaConcaveOn_iff {α : ℝ} {s : Set E} {f : E → ℝ} :
    IsAlphaConcaveOn α s f ↔
      0 < α ∧ (∀ x ∈ s, 0 ≤ f x) ∧ Convex ℝ (s ∩ Function.support f) ∧
        ∀ ⦃x⦄, x ∈ s → 0 < f x → ∀ ⦃y⦄, y ∈ s → 0 < f y →
          ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
            a * (f x) ^ α + b * (f y) ^ α ≤ (f (a • x + b • y)) ^ α := by
  refine ⟨fun ⟨hα, hnn, hc⟩ ↦ ⟨hα, hnn, hc.1, fun _ hx hfx _ hy hfy _ _ ha hb hab ↦ by
    simpa only [smul_eq_mul] using
      hc.2 ⟨hx, Function.mem_support.mpr hfx.ne'⟩ ⟨hy, Function.mem_support.mpr hfy.ne'⟩
        ha hb hab⟩, fun ⟨hα, hnn, hcv, hi⟩ ↦ ⟨hα, hnn, hcv, fun x hx y hy _ _ ha hb hab ↦ by
    simpa only [smul_eq_mul] using hi hx.1 (lt_of_le_of_ne (hnn x hx.1)
      (Ne.symm (Function.mem_support.mp hx.2))) hy.1 (lt_of_le_of_ne (hnn y hy.1)
      (Ne.symm (Function.mem_support.mp hy.2))) ha hb hab⟩⟩

/-- On a convex domain `s`, convexity of `s ∩ Function.support f` is automatic. -/
theorem isAlphaConcaveOn_iff_of_convex {α : ℝ} {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} :
    IsAlphaConcaveOn α s f ↔
      0 < α ∧ (∀ x ∈ s, 0 ≤ f x) ∧
        ∀ ⦃x⦄, x ∈ s → 0 < f x → ∀ ⦃y⦄, y ∈ s → 0 < f y →
          ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
            a * (f x) ^ α + b * (f y) ^ α ≤ (f (a • x + b • y)) ^ α := by
  rw [isAlphaConcaveOn_iff]
  refine ⟨fun ⟨hα, hnn, _, hi⟩ ↦ ⟨hα, hnn, hi⟩, fun ⟨hα, hnn, hi⟩ ↦ ⟨hα, hnn, ?_, hi⟩⟩
  intro x hx y hy a b ha hb hab
  have hfx := lt_of_le_of_ne (hnn x hx.1) (Ne.symm (Function.mem_support.mp hx.2))
  have hfy := lt_of_le_of_ne (hnn y hy.1) (Ne.symm (Function.mem_support.mp hy.2))
  have hsum : 0 < a * (f x) ^ α + b * (f y) ^ α := by
    rcases ha.eq_or_lt with rfl | hap
    · simpa [show b = 1 by linarith] using Real.rpow_pos_of_pos hfy α
    · exact add_pos_of_pos_of_nonneg (mul_pos hap (Real.rpow_pos_of_pos hfx α))
        (mul_nonneg hb (Real.rpow_nonneg hfy.le α))
  have hpos := hsum.trans_le (hi hx.1 hfx hy.1 hfy ha hb hab)
  refine ⟨hs hx.1 hy.1 ha hb hab, Function.mem_support.mpr fun h0 ↦ ?_⟩
  rw [h0, Real.zero_rpow hα.ne'] at hpos; exact lt_irrefl 0 hpos

@[simp, grind =] lemma isAlphaConcaveOn_zero {α : ℝ} {s : Set E} :
    IsAlphaConcaveOn α s (0 : E → ℝ) ↔ 0 < α :=
  ⟨fun h ↦ h.1, fun hα ↦ ⟨hα, fun _ _ ↦ le_rfl,
    by rw [Function.support_zero, inter_empty]; exact ⟨convex_empty, fun _ hx ↦ hx.elim⟩⟩⟩

namespace IsAlphaConcaveOn
variable {α : ℝ} {s t : Set E} {f g : E → ℝ}

/-- The exponent $\alpha$ is strictly positive. -/
theorem alpha_pos (hf : IsAlphaConcaveOn α s f) : 0 < α := hf.1

/-- `f` is nonnegative on `s`. -/
theorem nonneg (hf : IsAlphaConcaveOn α s f) {x : E} (hx : x ∈ s) : 0 ≤ f x := hf.2.1 x hx

/-- `x ↦ (f x) ^ α` is concave on `s ∩ Function.support f`. -/
theorem concaveOn (hf : IsAlphaConcaveOn α s f) :
    ConcaveOn ℝ (s ∩ Function.support f) (fun x ↦ (f x) ^ α) := hf.2.2

/-- The active support `s ∩ Function.support f` is convex. -/
theorem convex_inter_support (hf : IsAlphaConcaveOn α s f) : Convex ℝ (s ∩ Function.support f) :=
  hf.2.2.1

/-- For `x ∈ s`, membership in `s ∩ Function.support f` is equivalent to `0 < f x`. -/
theorem mem_inter_support_iff (hf : IsAlphaConcaveOn α s f) {x : E} (hx : x ∈ s) :
    x ∈ s ∩ Function.support f ↔ 0 < f x :=
  ⟨fun h ↦ lt_of_le_of_ne (hf.nonneg hx) (Ne.symm (Function.mem_support.mp h.2)),
    fun h ↦ ⟨hx, Function.mem_support.mpr h.ne'⟩⟩

/-- Every point `x ∈ s` with `0 < f x` lies in `s ∩ Function.support f`. -/
theorem apply_pos_mem_support (hf : IsAlphaConcaveOn α s f) {x : E} (hx : x ∈ s) (hfx : 0 < f x) :
    x ∈ s ∩ Function.support f := (hf.mem_inter_support_iff hx).mpr hfx

/-- Pointwise $\alpha$-power concavity inequality on `s`. -/
theorem apply_rpow_le (hf : IsAlphaConcaveOn α s f) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (hfx : 0 < f x) (hfy : 0 < f y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * (f x) ^ α + b * (f y) ^ α ≤ (f (a • x + b • y)) ^ α :=
  (isAlphaConcaveOn_iff.mp hf).2.2.2 hx hfx hy hfy ha hb hab

/-- Convex combinations of strictly positive points in `s` remain strictly positive. -/
theorem apply_pos_of_pos (hf : IsAlphaConcaveOn α s f) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (hfx : 0 < f x) (hfy : 0 < f y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    0 < f (a • x + b • y) := by
  have hm := hf.convex_inter_support (hf.apply_pos_mem_support hx hfx)
    (hf.apply_pos_mem_support hy hfy) ha hb hab
  exact (hf.mem_inter_support_iff hm.1).mp hm

/-- Congruence of `IsAlphaConcaveOn` under equality on `s`. -/
theorem congr (hf : IsAlphaConcaveOn α s f) (hfg : Set.EqOn f g s) : IsAlphaConcaveOn α s g := by
  have hs : s ∩ Function.support f = s ∩ Function.support g := by
    ext x; simp only [mem_inter_iff, Function.mem_support]; exact and_congr_right fun hx ↦ by
      rw [hfg hx]
  exact ⟨hf.alpha_pos, fun x hx ↦ hfg hx ▸ hf.nonneg hx,
    hs ▸ hf.concaveOn.congr fun x hx ↦ by dsimp only; rw [hfg hx.1]⟩

/-- Scaling by a nonnegative constant preserves `IsAlphaConcaveOn`. -/
theorem const_mul (hf : IsAlphaConcaveOn α s f) {c : ℝ} (hc : 0 ≤ c) :
    IsAlphaConcaveOn α s (fun x ↦ c * f x) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · exact (show (fun x : E ↦ (0 : ℝ) * f x) = (0 : E → ℝ) by ext; simp) ▸
      isAlphaConcaveOn_zero.mpr hf.alpha_pos
  · have hs : s ∩ Function.support (fun x ↦ c * f x) = s ∩ Function.support f := by
      ext x; simp [hc_pos.ne']
    have hsc : ConcaveOn ℝ (s ∩ Function.support f) (fun x ↦ c ^ α * (f x) ^ α) := by
      simpa only [Pi.smul_apply, smul_eq_mul] using hf.concaveOn.smul (Real.rpow_nonneg hc_pos.le α)
    exact ⟨hf.alpha_pos, fun _ hx ↦ mul_nonneg hc_pos.le (hf.nonneg hx),
      hs ▸ hsc.congr fun x hx ↦ (Real.mul_rpow hc_pos.le (hf.nonneg hx.1)).symm⟩

end IsAlphaConcaveOn

/-- Construct `IsAlphaConcaveOn α s f` from concavity of `x ↦ (f x) ^ α` on a superset `t`. -/
theorem isAlphaConcaveOn_of_concaveOn_subset {α : ℝ} (hα : 0 < α) {s t : Set E} {f : E → ℝ}
    (hs : Convex ℝ s) (hnn : ∀ x ∈ s, 0 ≤ f x) (hsub : s ∩ Function.support f ⊆ t)
    (hconc : ConcaveOn ℝ t (fun x ↦ (f x) ^ α)) : IsAlphaConcaveOn α s f := by
  rw [isAlphaConcaveOn_iff_of_convex hs]
  exact ⟨hα, hnn, fun _ hx hfx _ hy hfy _ _ ha hb hab ↦ by
    simpa only [smul_eq_mul] using hconc.2 (hsub ⟨hx, Function.mem_support.mpr hfx.ne'⟩)
      (hsub ⟨hy, Function.mem_support.mpr hfy.ne'⟩) ha hb hab⟩

/-- Construct `IsAlphaConcaveOn α s f` from concavity of `x ↦ (f x) ^ α` on `s`. -/
theorem isAlphaConcaveOn_of_concaveOn {α : ℝ} (hα : 0 < α) {s : Set E} {f : E → ℝ}
    (hnn : ∀ x ∈ s, 0 ≤ f x) (hconc : ConcaveOn ℝ s (fun x ↦ (f x) ^ α)) :
    IsAlphaConcaveOn α s f :=
  isAlphaConcaveOn_of_concaveOn_subset hα hconc.1 hnn inter_subset_left hconc

end Core

end Convex
