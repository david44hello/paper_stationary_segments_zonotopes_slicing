-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Uniform
public import Segments.Ext.PaperLib.Geometry.IsotropicConvex.Berwald.Inequality
public import Segments.Ext.TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

@[expose] public section
noncomputable section

namespace Segments
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal Pointwise

/-!
# Berwald's inequality and the normalized chord law (Section 3)

The Euclidean coordinates have the same volume as the product coordinates of `Vec`.
As in PaperLib's `Convex.isAlphaConcaveOn_volumeReal_superlevel_of_concaveOn`,
we apply Brunn–Minkowski to nonempty superlevel sets. We keep the conclusion on
the whole interval, including a last superlevel set that may have zero volume.
-/

variable {h : ℕ} {Q : Set (Vec h)} {f : Vec h → ℝ}

private def berwaldEquiv (h : ℕ) : EuclideanSpace ℝ (Fin h) ≃L[ℝ] Vec h :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin h => ℝ)

private theorem berwald_preserving (h : ℕ) :
    MeasurePreserving (berwaldEquiv h) volume volume :=
  PiLp.volume_preserving_ofLp (Fin h)

private theorem berwald_volume (S : Set (Vec h)) :
    volume.real (berwaldEquiv h ⁻¹' S) = volume.real S := by
  rw [measureReal_def, measureReal_def, (berwald_preserving h).measure_preimage_emb
    (berwaldEquiv h).toHomeomorph.measurableEmbedding]

private theorem berwald_integral (S : Set (Vec h)) (g : Vec h → ℝ) :
    (∫ x in berwaldEquiv h ⁻¹' S, g (berwaldEquiv h x)) = ∫ x in S, g x :=
  (berwald_preserving h).setIntegral_preimage_emb
    (berwaldEquiv h).toHomeomorph.measurableEmbedding g S

/-- Brunn–Minkowski in product coordinates, with an upper bound on the sum set. -/
private theorem berwald_bm (hh : 2 ≤ h) {A B S : Set (Vec h)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hc : Convex ℝ B)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hS : volume S ≠ ∞)
    (hsub : a • A + b • B ⊆ S) :
    a * volume.real A ^ ((h : ℝ)⁻¹) + b * volume.real B ^ ((h : ℝ)⁻¹) ≤
      volume.real S ^ ((h : ℝ)⁻¹) := by
  let e := berwaldEquiv h
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin h)) ≠ 0 := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hpre : a • (e ⁻¹' A) + b • (e ⁻¹' B) ⊆ e ⁻¹' S := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    rw [mem_preimage, map_add, map_smul, map_smul]
    exact hsub ⟨_, ⟨e x, hx, rfl⟩, _, ⟨e y, hy, rfl⟩, rfl⟩
  have hfin : volume (e ⁻¹' S) ≠ ∞ := by
    rw [(berwald_preserving h).measure_preimage_emb e.toHomeomorph.measurableEmbedding]
    exact hS
  have hconv : Convex ℝ (e ⁻¹' B) := hc.linear_preimage e.toLinearMap
  have hm := TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le hdim
    (hA.preimage e.surjective) (hB.preimage e.surjective)
    (hconv.nullMeasurableSet volume) ha hb
    (ne_top_of_le_ne_top hfin (measure_mono hpre))
  have hle := hm.trans (Real.rpow_le_rpow measureReal_nonneg
    (measureReal_mono hpre hfin) (by positivity))
  simpa only [finrank_euclideanSpace_fin, e, berwald_volume] using hle

/-- The normalized survival has concave `h`-th root up to every attained level.
Only concavity and the witness for `M` are needed of the function. -/
theorem berwald_survival_concave (hh : 2 ≤ h) (hQ : Body Q)
    (hc : ConcaveOn ℝ Q f) {M : ℝ} (hM : ∃ x ∈ Q, M ≤ f x) :
    ConcaveOn ℝ (Icc 0 M) (fun t =>
      (volume.real {x ∈ Q | t ≤ f x} / volume.real Q) ^ ((h : ℝ)⁻¹)) := by
  let S (t : ℝ) := {x ∈ Q | t ≤ f x}
  have hne (t : ℝ) (ht : t ∈ Icc 0 M) : (S t).Nonempty := by
    obtain ⟨x, hx, hfx⟩ := hM
    exact ⟨x, hx, ht.2.trans hfx⟩
  have hroot : ConcaveOn ℝ (Icc 0 M) (fun t => volume.real (S t) ^ ((h : ℝ)⁻¹)) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro s hs t ht a b ha hb hab
    simp only [smul_eq_mul]
    refine berwald_bm hh (hne s hs) (hne t ht) (hc.convex_ge t) ha hb
      (ne_top_of_le_ne_top hQ.compact.measure_lt_top.ne (measure_mono fun _ hx => hx.1)) ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨hQ.convex hx.1 hy.1 ha hb hab, ?_⟩
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (hc.2 hx.1 hy.1 ha hb hab)
  refine (hroot.smul (inv_nonneg.mpr
    (Real.rpow_nonneg hQ.vol_pos.le ((h : ℝ)⁻¹)))).congr ?_
  intro t _
  dsimp only [S, smul_eq_mul]
  rw [Real.div_rpow measureReal_nonneg hQ.vol_pos.le, div_eq_inv_mul]

/-! ### The first three real binomial coefficients -/

private theorem berwald_binom_one (n : ℕ) : Convex.realBinom n 1 = (n : ℝ) + 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Convex.realBinom_succ, ih, Nat.cast_succ]
    field_simp
    ring

private theorem berwald_binom_two (n : ℕ) :
    Convex.realBinom n 2 = ((n : ℝ) + 1) * (n + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Convex.realBinom_succ, ih, Nat.cast_succ]
    field_simp
    ring

private theorem berwald_binom_three (n : ℕ) :
    Convex.realBinom n 3 = ((n : ℝ) + 1) * (n + 2) * (n + 3) / 6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Convex.realBinom_succ, ih, Nat.cast_succ]
    field_simp
    ring

/-- Berwald with lower exponent one, for a nonnegative concave function of mean one. -/
theorem berwald_avg_pow_le (hh : 2 ≤ h) (hQ : Body Q) (hf : Measurable f)
    (hn : ∀ x ∈ Q, 0 ≤ f x) (hc : ConcaveOn ℝ Q f) (ha : avg Q f = 1)
    {k : ℕ} (hk : 1 ≤ k) :
    Convex.realBinom h k * avg Q (fun x => f x ^ k) ≤ ((h : ℝ) + 1) ^ k := by
  let : NeZero h := ⟨by omega⟩
  let e := berwaldEquiv h
  have hK : IsCompact (e ⁻¹' Q) := e.toHomeomorph.isCompact_preimage.mpr hQ.compact
  have hvol : 0 < volume.real (e ⁻¹' Q) := (berwald_volume Q).symm ▸ hQ.vol_pos
  have hconc : ConcaveOn ℝ (e ⁻¹' Q) (f ∘ e) := hc.comp_linearMap e.toLinearMap
  have hle := Convex.berwald_integral_rpow_le hconc.1 hK hvol
    (hf.comp (berwald_preserving h).measurable).aemeasurable
    (fun x hx => hn (e x) hx) hconc (p := 1) (q := (k : ℝ)) one_pos (by exact_mod_cast hk)
  simp only [finrank_euclideanSpace_fin, e, berwald_volume, Function.comp_apply,
    inv_one, Real.rpow_one, Real.rpow_natCast, berwald_binom_one] at hle
  rw [berwald_integral Q (fun y => f y ^ k), berwald_integral Q f,
    mul_assoc, ← div_eq_inv_mul, mul_assoc, ← div_eq_inv_mul] at hle
  change (Convex.realBinom h k * avg Q (fun x => f x ^ k)) ^ ((k : ℝ)⁻¹) ≤
    ((h : ℝ) + 1) * avg Q f at hle
  rw [ha, mul_one] at hle
  have hb : 0 ≤ Convex.realBinom h k * avg Q (fun x => f x ^ k) :=
    mul_nonneg (Convex.realBinom_pos h (by linarith [Nat.cast_nonneg (α := ℝ) k])).le
      (div_nonneg (setIntegral_nonneg hQ.compact.measurableSet
        (fun x hx => pow_nonneg (hn x hx) k)) hQ.vol_pos.le)
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg hb _) hle k
  rwa [Real.rpow_inv_natCast_pow hb (by omega : k ≠ 0)] at hp

/-- Sharp second moment of the normalized law. -/
theorem berwald_avg_sq_le (hh : 2 ≤ h) (hQ : Body Q) (hf : Measurable f)
    (hn : ∀ x ∈ Q, 0 ≤ f x) (hc : ConcaveOn ℝ Q f) (ha : avg Q f = 1) :
    avg Q (fun x => f x ^ 2) ≤ 2 * ((h : ℝ) + 1) / (h + 2) := by
  have hle := berwald_avg_pow_le hh hQ hf hn hc ha (k := 2) (by decide)
  rw [Nat.cast_ofNat, berwald_binom_two, ← le_div_iff₀' (by positivity)] at hle
  refine hle.trans_eq ?_
  field_simp

/-- The sharp cubic moment bound, before discarding the dimension factor. -/
theorem berwald_avg_cube_le_sharp (hh : 2 ≤ h) (hQ : Body Q) (hf : Measurable f)
    (hn : ∀ x ∈ Q, 0 ≤ f x) (hc : ConcaveOn ℝ Q f) (ha : avg Q f = 1) :
    avg Q (fun x => f x ^ 3) ≤ 6 * ((h : ℝ) + 1) ^ 2 / ((h + 2) * (h + 3)) := by
  have hle := berwald_avg_pow_le hh hQ hf hn hc ha (k := 3) (by decide)
  rw [Nat.cast_ofNat, berwald_binom_three, ← le_div_iff₀' (by positivity)] at hle
  refine hle.trans_eq ?_
  field_simp

/-- Dimension-free third moment estimate in Section 3. -/
theorem berwald_avg_cube_le (hh : 2 ≤ h) (hQ : Body Q) (hf : Measurable f)
    (hn : ∀ x ∈ Q, 0 ≤ f x) (hc : ConcaveOn ℝ Q f) (ha : avg Q f = 1) :
    avg Q (fun x => f x ^ 3) ≤ 6 := by
  refine (berwald_avg_cube_le_sharp hh hQ hf hn hc ha).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) h]

/-- Symmetry and the midpoint inequality bound `f` by twice its value at zero.
This gives integrability up to the boundary without a continuity hypothesis. -/
theorem berwald_integrableOn_pow (hQ : Body Q) (hf : Measurable f)
    (hn : ∀ x ∈ Q, 0 ≤ f x) (hc : ConcaveOn ℝ Q f) (k : ℕ) :
    IntegrableOn (fun x => f x ^ k) Q volume := by
  refine IntegrableOn.of_bound hQ.compact.measure_lt_top
    (hf.pow_const k).aestronglyMeasurable ((2 * f 0) ^ k) ?_
  filter_upwards [ae_restrict_mem hQ.compact.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hn x hx) k)]
  refine pow_le_pow_left₀ (hn x hx) ?_ k
  have hy := (hQ.symm x).mp hx
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hm := hc.2 hx hy half half (by norm_num)
  rw [smul_neg, add_neg_cancel, smul_eq_mul, smul_eq_mul] at hm
  linarith [hn (-x) hy]

/-- The centered second moment estimate in Section 3. -/
theorem berwald_avg_sub_one_sq_le (hh : 2 ≤ h) (hQ : Body Q) (hf : Measurable f)
    (hn : ∀ x ∈ Q, 0 ≤ f x) (hc : ConcaveOn ℝ Q f) (ha : avg Q f = 1) :
    avg Q (fun x => (f x - 1) ^ 2) ≤ (h : ℝ) / (h + 2) := by
  have hi : Integrable f (volume.restrict Q) := by
    simpa only [IntegrableOn, pow_one] using berwald_integrableOn_pow hQ hf hn hc 1
  have hs : Integrable (fun x => f x ^ 2) (volume.restrict Q) :=
    berwald_integrableOn_pow hQ hf hn hc 2
  have hsub : Integrable (fun x => f x ^ 2 - 2 * f x) (volume.restrict Q) :=
    hs.sub (hi.const_mul 2)
  have h1 : Integrable (fun _ => (1 : ℝ)) (volume.restrict Q) :=
    integrableOn_const hQ.compact.measure_lt_top.ne
  calc
    avg Q (fun x => (f x - 1) ^ 2) = avg Q (fun x => f x ^ 2) - 2 * avg Q f + 1 := by
      have he (x : Vec h) : (f x - 1) ^ 2 = f x ^ 2 - 2 * f x + 1 := by ring
      simp only [avg, he]
      rw [integral_add hsub h1, integral_sub hs (hi.const_mul 2),
        integral_const_mul, setIntegral_const, smul_eq_mul]
      field_simp [hQ.vol_pos.ne']
    _ ≤ 2 * ((h : ℝ) + 1) / (h + 2) - 2 * 1 + 1 := by
      rw [ha]
      linarith only [berwald_avg_sq_le hh hQ hf hn hc ha]
    _ = (h : ℝ) / (h + 2) := by
      field_simp
      ring

end Segments
