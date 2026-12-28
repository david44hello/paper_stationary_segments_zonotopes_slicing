-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Berwald

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false

open Set MeasureTheory
namespace Eigen

/-! ## Berwald on the positive half of a symmetric body

The even moments do not change on passing to the positive half. On that
convex set the coordinate is nonnegative and affine, so Berwald with
exponents two and four gives the required sharp comparison. -/

variable {h : ℕ} {Q : Set (Vec h)}

private theorem integral_even (hQ : Body Q) {l : Vec h →ₗ[ℝ] ℝ} (hl : l ≠ 0)
    {f : Vec h → ℝ} (hf : Continuous f) (he : ∀ x, f (-x) = f x) :
    (∫ x in Q, f x) = 2 * ∫ x in {x ∈ Q | 0 ≤ l x}, f x := by
  let A := {x ∈ Q | 0 ≤ l x}
  let B := Neg.neg ⁻¹' A
  have memB (x : Vec h) : x ∈ B ↔ x ∈ Q ∧ l x ≤ 0 := by
    change (-x ∈ Q ∧ 0 ≤ l (-x)) ↔ _
    rw [← hQ.symm x, map_neg, neg_nonneg]
  have hu : Q = A ∪ B := by
    ext x
    rw [mem_union, memB]
    change x ∈ Q ↔ (x ∈ Q ∧ 0 ≤ l x) ∨ _
    have := le_total 0 (l x)
    tauto
  have hd : AEDisjoint volume A B := by
    have hker : LinearMap.ker l ≠ ⊤ := mt LinearMap.ker_eq_top.mp hl
    refine measure_mono_null (t := (LinearMap.ker l : Set (Vec h))) ?_
      (Measure.addHaar_submodule volume _ hker)
    intro x hx
    exact LinearMap.mem_ker.mpr (le_antisymm ((memB x).mp hx.2).2 hx.1.2)
  have hA : MeasurableSet A := hQ.compact.measurableSet.inter
    (measurableSet_le measurable_const l.continuous_of_finiteDimensional.measurable)
  have hB : MeasurableSet B := hA.preimage measurable_neg
  have hi := hf.continuousOn.integrableOn_compact hQ.compact (μ := volume)
  have hia : IntegrableOn f A := hi.mono_set fun _ hx => hx.1
  have hib : IntegrableOn f B := hi.mono_set fun x hx => ((memB x).mp hx).1
  have href : (∫ x in B, f x) = ∫ x in A, f x := by
    have hm := (Measure.measurePreserving_neg (volume : Measure (Vec h))).setIntegral_preimage_emb
      (MeasurableEquiv.neg (Vec h)).measurableEmbedding f A
    simp only [he] at hm
    exact hm
  calc
    (∫ x in Q, f x) = ∫ x in A ∪ B, f x := congrArg (fun S => ∫ x in S, f x) hu
    _ = _ := by rw [setIntegral_union₀ hd hB.nullMeasurableSet hia hib, href, two_mul]

private theorem binom_two (n : ℕ) :
    Convex.realBinom n 2 = ((n : ℝ) + 1) * (n + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Convex.realBinom_succ, ih, Nat.cast_succ]
    field_simp
    ring

private theorem binom_four (n : ℕ) :
    Convex.realBinom n 4 = ((n : ℝ) + 1) * (n + 2) * (n + 3) * (n + 4) / 24 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Convex.realBinom_succ, ih, Nat.cast_succ]
    field_simp
    ring

private theorem berwald_two_four {S : Set (Vec h)} (hh : 0 < h)
    (hconv : Convex ℝ S) (hcomp : IsCompact S) (hvol : 0 < volume.real S)
    (l : Vec h →ₗ[ℝ] ℝ) (hn : ∀ x ∈ S, 0 ≤ l x) :
    Convex.realBinom h 4 * avg S (fun x => l x ^ 4) ≤
      (Convex.realBinom h 2 * avg S (fun x => l x ^ 2)) ^ 2 := by
  let : NeZero h := ⟨hh.ne'⟩
  let e : EuclideanSpace ℝ (Fin h) ≃L[ℝ] Vec h :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin h => ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin h)
  have he := e.toHomeomorph.measurableEmbedding
  have hve : volume.real (e ⁻¹' S) = volume.real S := by
    rw [measureReal_def, measureReal_def, hmp.measure_preimage_emb he]
  have hi (k : ℕ) : (∫ x in e ⁻¹' S, l (e x) ^ k) = ∫ x in S, l x ^ k :=
    hmp.setIntegral_preimage_emb he (fun y => l y ^ k) S
  have hc : ConcaveOn ℝ S l := by
    refine ⟨hconv, ?_⟩
    intro x hx y hy a b ha hb hab
    rw [map_add, map_smul, map_smul]
  have hc' : ConcaveOn ℝ (e ⁻¹' S) (l ∘ e) := hc.comp_linearMap e.toLinearMap
  have hle := Convex.berwald_integral_rpow_le hc'.1
    (e.toHomeomorph.isCompact_preimage.mpr hcomp) (hve.symm ▸ hvol)
    (l.continuous_of_finiteDimensional.measurable.comp hmp.measurable).aemeasurable
    (fun x hx => hn (e x) hx) hc' (p := ((2 : ℕ) : ℝ)) (q := ((4 : ℕ) : ℝ))
    (by norm_num) (by norm_num)
  simp only [finrank_euclideanSpace_fin, hve, Function.comp_apply, Real.rpow_natCast,
    hi, mul_assoc, ← div_eq_inv_mul] at hle
  let A := Convex.realBinom h 4 * avg S (fun x => l x ^ 4)
  let B := Convex.realBinom h 2 * avg S (fun x => l x ^ 2)
  have ha : 0 ≤ A := mul_nonneg (Convex.realBinom_pos _ (by norm_num)).le
    (div_nonneg (integral_nonneg fun _ => by positivity) hvol.le)
  have hb : 0 ≤ B := mul_nonneg (Convex.realBinom_pos _ (by norm_num)).le
    (div_nonneg (integral_nonneg fun _ => sq_nonneg _) hvol.le)
  calc
    A = (A ^ (((4 : ℕ) : ℝ)⁻¹)) ^ 4 :=
      (Real.rpow_inv_natCast_pow ha (by decide : (4 : ℕ) ≠ 0)).symm
    _ ≤ (B ^ (((2 : ℕ) : ℝ)⁻¹)) ^ 4 :=
      pow_le_pow_left₀ (Real.rpow_nonneg ha _) (by simpa only [Nat.cast_ofNat, A, B, avg] using hle) _
    _ = B ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul,
        Real.rpow_inv_natCast_pow hb (by decide : (2 : ℕ) ≠ 0)]

/-- Fourth moment of a linear coordinate of the uniform distribution on an
origin-symmetric convex body. The zero coordinate is allowed. -/
theorem linear_fourth_moment (hh : 0 < h) (hQ : Body Q) (l : Vec h →ₗ[ℝ] ℝ) :
    avg Q (fun x => l x ^ 4) ≤
      6 * ((h : ℝ) + 1) * (h + 2) / ((h + 3) * (h + 4)) *
        avg Q (fun x => l x ^ 2) ^ 2 := by
  by_cases hl : l = 0
  · simp [hl, avg]
  let S := {x ∈ Q | 0 ≤ l x}
  have hcomp : IsCompact S :=
    hQ.compact.inter_right (isClosed_le continuous_const l.continuous_of_finiteDimensional)
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    refine ⟨hQ.convex hx.1 hy.1 ha hb hab, ?_⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)
  have hv : volume.real Q = 2 * volume.real S := by
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using
      integral_even hQ hl (continuous_const (y := (1 : ℝ))) (fun _ => rfl)
  have hs : 0 < volume.real S := by linarith [hQ.vol_pos]
  have hmoment (n : ℕ) (he : Even n) :
      avg Q (fun x => l x ^ n) = avg S (fun x => l x ^ n) := by
    have hi := integral_even hQ hl (f := fun x => l x ^ n)
      (l.continuous_of_finiteDimensional.pow n)
      (fun x => by rw [map_neg, he.neg_pow])
    rw [avg, avg, hi, hv, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hmoment 4 (by decide), hmoment 2 (by decide)]
  have hle := berwald_two_four hh hconv hcomp hs l (fun _ hx => hx.2)
  rw [binom_two, binom_four] at hle
  have hp : 0 < ((h : ℝ) + 1) * (h + 2) * (h + 3) * (h + 4) / 24 := by positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  exact hle.trans_eq (by field_simp; ring)

/-- In vector notation, the directional bound of Section 6. -/
theorem direction_fourth_moment (hh : 0 < h) (hQ : Body Q) (v : Vec h) :
    avg Q (fun x => dotProduct v x ^ 4) ≤
      6 * ((h : ℝ) + 1) * (h + 2) / ((h + 3) * (h + 4)) *
        avg Q (fun x => dotProduct v x ^ 2) ^ 2 :=
  linear_fourth_moment hh hQ (dotProductBilin ℝ ℝ v)

end Eigen
end Segments
