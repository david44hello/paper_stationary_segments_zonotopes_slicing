-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

/-! The analytic part of Lemma A.1. We use comparison polynomials whose roots are
fixed independently of the density. Their first few moments vanish, so the
comparison lines can be chosen to interpolate the density at these roots. -/

namespace MarginalDensity

open intervalIntegral

variable {T : ℝ} {f : ℝ → ℝ}

private lemma affine_moment (T m c : ℝ) (n : ℕ) :
    (∫ x in (0 : ℝ)..T, x ^ n * (m * x + c)) =
      m * (T ^ (n+2) / (n+2 : ℝ)) + c * (T ^ (n+1) / (n+1 : ℝ)) := by
  have h (x : ℝ) : x ^ n * (m * x + c) = m * x ^ (n+1) + c * x ^ n := by ring
  simp_rw [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  · simp only [Nat.cast_add, Nat.cast_one, zero_pow (Nat.succ_ne_zero _), sub_zero]
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma affine_mass (T m c : ℝ) :
    (∫ x in (0 : ℝ)..T, m * x + c) = m * (T ^ 2 / 2) + c * T := by
  simpa using affine_moment T m c 0

private lemma int_quad (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T)) (a : ℝ) :
    (∫ x in (0 : ℝ)..T, (x^2 - a) * f x) =
      (∫ x in (0 : ℝ)..T, x^2 * f x) - a * ∫ x in (0 : ℝ)..T, f x := by
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
  · exact ContinuousOn.intervalIntegrable_of_Icc hT (by fun_prop)
  · exact ContinuousOn.intervalIntegrable_of_Icc hT (by fun_prop)

private lemma int_quartic (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T)) (a b : ℝ) :
    (∫ x in (0 : ℝ)..T, (x^4 - a * x^2 + b) * f x) =
      (∫ x in (0 : ℝ)..T, x^4 * f x) - a * (∫ x in (0 : ℝ)..T, x^2 * f x) +
      b * ∫ x in (0 : ℝ)..T, f x := by
  simp_rw [add_mul, sub_mul, mul_assoc a]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  all_goals exact ContinuousOn.intervalIntegrable_of_Icc hT (by fun_prop)

private lemma chord {x y z : ℝ} (hf : ConcaveOn ℝ (Icc 0 T) f)
    (hx : x ∈ Icc 0 T) (hz : z ∈ Icc 0 T) (hxy : x < y) (hyz : y < z) :
    (z - y) * f x + (y - x) * f z ≤ (z - x) * f y := by
  have h := hf.neg.secant_mono_aux1 hx hz hxy hyz
  simp only [Pi.neg_apply] at h
  linarith only [h]

/-- A concave graph is above the line on the right of a contact point
until the right endpoint, and below its extension to the left. -/
private lemma compare_line (hf : ConcaveOn ℝ (Icc 0 T) f) {a b m c : ℝ}
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a < b)
    (hfa : f a = m * a + c) (hfb : m * b + c ≤ f b)
    {x : ℝ} (hx : x ∈ Icc 0 T) :
    (x ≤ a → f x ≤ m * x + c) ∧ (a ≤ x → x ≤ b → m * x + c ≤ f x) := by
  constructor
  · intro hxa
    rcases hxa.eq_or_lt with rfl | hxa
    · exact hfa.le
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
    have h := chord hf hx hb hxa hab
    rw [hfa] at h
    linarith only [h, mul_le_mul_of_nonneg_left hfb (sub_nonneg.mpr hxa.le)]
  · intro hax hxb
    rcases hax.eq_or_lt with rfl | hax
    · exact hfa.ge
    rcases hxb.eq_or_lt with rfl | hxb
    · exact hfb
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
    linarith only [chord hf ha hb hax hxb, congrArg (fun y => (b - x) * y) hfa,
      mul_le_mul_of_nonneg_left hfb (sub_nonneg.mpr hax.le)]

private lemma lower_support (hT : 0 < T) (hc : ContinuousOn f (Icc 0 T))
    (hd : AntitoneOn f (Icc 0 T)) (h0 : (∫ x in (0 : ℝ)..T, f x) = 1)
    (h2 : (∫ x in (0 : ℝ)..T, x^2 * f x) = 1) : 3 ≤ T^2 := by
  let a := √(T^2 / 3)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a^2 = T^2 / 3 := Real.sq_sqrt (by positivity)
  have haT : a ∈ Icc 0 T := ⟨ha, by nlinarith [sq_nonneg T]⟩
  have h : (∫ x in (0 : ℝ)..T, (x^2 - T^2 / 3) * f x) ≤
      ∫ x in (0 : ℝ)..T, (x^2 - T^2 / 3) * f a := by
    apply intervalIntegral.integral_mono_on hT.le
      (ContinuousOn.intervalIntegrable_of_Icc hT.le (by fun_prop))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro x hx
    rcases le_total x a with hxa | hax
    · exact mul_le_mul_of_nonpos_left (hd hx haT hxa)
        (sub_nonpos.mpr ((pow_le_pow_left₀ hx.1 hxa 2).trans_eq ha2))
    · exact mul_le_mul_of_nonneg_left (hd haT hx hax)
        (sub_nonneg.mpr (ha2.symm.trans_le (pow_le_pow_left₀ ha hax 2)))
  rw [int_quad hT.le hc, h0, h2, int_quad hT.le continuousOn_const,
    intervalIntegral.integral_mul_const, integral_pow, intervalIntegral.integral_const,
    smul_eq_mul] at h
  norm_num at h
  linarith

/-- Compare at the root of the centered quadratic for the triangular law. -/
private lemma upper_support (hT : 0 < T) (hc : ContinuousOn f (Icc 0 T))
    (hf : ConcaveOn ℝ (Icc 0 T) f) (hn : 0 ≤ f T)
    (h0 : (∫ x in (0 : ℝ)..T, f x) = 1)
    (h2 : (∫ x in (0 : ℝ)..T, x^2 * f x) = 1) :
    T^2 ≤ 6 ∧ (T^2 = 6 → ∀ x ∈ Icc 0 T, f x = 2 * (T - x) / T^2) := by
  let a := √(T^2 / 6)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a^2 = T^2 / 6 := Real.sq_sqrt (by positivity)
  have haT : a < T := by nlinarith [sq_pos_of_pos hT]
  let m := f a / (a - T)
  let g (x : ℝ) := m * x + -(m * T)
  have hfa : f a = g a := by
    dsimp [g, m]
    field_simp [sub_ne_zero.mpr haT.ne]
    ring
  have hfg (x : ℝ) (hx : x ∈ Icc 0 T) :
      (x^2 - T^2 / 6) * g x ≤ (x^2 - T^2 / 6) * f x := by
    have hl := compare_line hf ⟨ha, haT.le⟩ ⟨hT.le, le_rfl⟩ haT hfa
      (by simpa using hn) hx
    rcases le_total x a with hxa | hax
    · exact mul_le_mul_of_nonpos_left (hl.1 hxa)
        (sub_nonpos.mpr ((pow_le_pow_left₀ hx.1 hxa 2).trans_eq ha2))
    · exact mul_le_mul_of_nonneg_left (hl.2 hax hx.2)
        (sub_nonneg.mpr (ha2.symm.trans_le (pow_le_pow_left₀ ha hax 2)))
  have hcg : ContinuousOn g (Icc 0 T) := by unfold g; fun_prop
  have hleft : (∫ x in (0 : ℝ)..T, (x^2 - T^2 / 6) * g x) = 0 := by
    rw [int_quad hT.le hcg]
    unfold g
    rw [affine_moment, affine_mass]
    norm_num
    ring
  have hright : (∫ x in (0 : ℝ)..T, (x^2 - T^2 / 6) * f x) = 1 - T^2 / 6 := by
    rw [int_quad hT.le hc, h2, h0, mul_one]
  have hcg' : ContinuousOn (fun x => (x^2 - T^2 / 6) * g x) (Icc 0 T) := by fun_prop
  have hcf' : ContinuousOn (fun x => (x^2 - T^2 / 6) * f x) (Icc 0 T) := by fun_prop
  constructor
  · have h := intervalIntegral.integral_mono_on (μ := volume) hT.le
      (hcg'.intervalIntegrable_of_Icc hT.le) (hcf'.intervalIntegrable_of_Icc hT.le) hfg
    rw [hleft, hright] at h
    linarith
  intro he
  have heq (x : ℝ) (hx : x ∈ Icc 0 T) : f x = g x := by
    by_cases hxa : x = a
    · exact hxa.symm ▸ hfa
    have hne : x^2 - T^2 / 6 ≠ 0 := by
      have := hx.1
      intro he'
      apply hxa
      nlinarith [sq_nonneg (x - a)]
    apply mul_left_cancel₀ hne
    refine le_antisymm ?_ (hfg x hx)
    by_contra! hlt
    have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT
      hcg' hcf' (fun y hy => hfg y (Ioc_subset_Icc_self hy)) ⟨x, hx, hlt⟩
    rw [hleft, hright, he] at h
    norm_num at h
  have hm : (∫ x in (0 : ℝ)..T, g x) = 1 := by
    rw [← h0]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT.le]
    exact fun x hx => (heq x hx).symm
  unfold g at hm
  rw [affine_mass] at hm
  intro x hx
  rw [heq x hx, eq_div_iff (by positivity)]
  unfold g
  linear_combination 2 * (T - x) * hm

/-- On the interval ending at √3 the quartic has mean zero. Inside that
interval compare with the constant density at its other positive root. -/
private lemma lower_fourth (hT : 0 < T) (hc : ContinuousOn f (Icc 0 T))
    (hn : ∀ x ∈ Icc 0 T, 0 ≤ f x) (hd : AntitoneOn f (Icc 0 T))
    (h0 : (∫ x in (0 : ℝ)..T, f x) = 1)
    (h2 : (∫ x in (0 : ℝ)..T, x^2 * f x) = 1) (h3 : 3 ≤ T^2) :
    9 / 5 ≤ ∫ x in (0 : ℝ)..T, x^4 * f x := by
  let a := √(3/5 : ℝ)
  let b := √(3 : ℝ)
  let q (x : ℝ) := x^4 - 18 / 5 * x^2 + 9 / 5
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a^2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have hb2 : b^2 = 3 := Real.sq_sqrt (by norm_num)
  have hbT : b ≤ T := by nlinarith
  have haT : a ∈ Icc 0 T := ⟨ha, by nlinarith⟩
  have hq (x : ℝ) : q x = (x^2 - a^2) * (x^2 - b^2) := by
    rw [ha2, hb2]
    unfold q
    ring
  have hline : (∫ x in (0 : ℝ)..b, q x * f a) = 0 := by
    unfold q
    rw [int_quartic hb continuousOn_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, integral_pow, integral_pow,
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num
    linear_combination (b^3 / 5 - 3 * b / 5) * f a * hb2
  have hqc : ContinuousOn (fun x => q x * f x) (Icc 0 T) := by unfold q; fun_prop
  have hi := (hqc.mono (Icc_subset_Icc_right hbT)).intervalIntegrable_of_Icc (μ := volume) hb
  have hj := (hqc.mono (Icc_subset_Icc_left hb)).intervalIntegrable_of_Icc (μ := volume) hbT
  have hmain : 0 ≤ ∫ x in (0 : ℝ)..b, q x * f x := by
    refine hline.ge.trans ?_
    apply intervalIntegral.integral_mono_on hb _ hi
    · intro x hx
      have hxT : x ∈ Icc 0 T := ⟨hx.1, hx.2.trans hbT⟩
      have hxb := sub_nonpos.mpr (pow_le_pow_left₀ hx.1 hx.2 2)
      rw [hq]
      rcases le_total x a with hxa | hax
      · exact mul_le_mul_of_nonneg_left (hd hxT haT hxa)
          (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hx.1 hxa 2)) hxb)
      · exact mul_le_mul_of_nonpos_left (hd haT hxT hax)
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (pow_le_pow_left₀ ha hax 2)) hxb)
    · exact Continuous.intervalIntegrable (by unfold q; fun_prop) _ _
  have htail : 0 ≤ ∫ x in b..T, q x * f x := by
    apply intervalIntegral.integral_nonneg hbT
    intro x hx
    have hx2 := pow_le_pow_left₀ hb hx.1 2
    rw [hq]
    exact mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hx2))
      (hn x ⟨hb.trans hx.1, hx.2⟩)
  have h := add_nonneg hmain htail
  rw [intervalIntegral.integral_add_adjacent_intervals hi hj] at h
  unfold q at h
  rw [int_quartic hT.le hc, h0, h2] at h
  linarith

private lemma roots (hT : 0 < T) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ T ∧ ∀ x : ℝ,
      x^4 - 4 * T^2 / 5 * x^2 + T^4 / 15 = (x^2 - a^2) * (x^2 - b^2) := by
  let d := √(7 / 75 : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hd2 : d^2 = 7 / 75 := Real.sq_sqrt (by norm_num)
  have hd' : d < 2/5 := by nlinarith
  let a := √(T^2 * (2/5 - d))
  let b := √(T^2 * (2/5 + d))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a^2 = T^2 * (2/5 - d) :=
    Real.sq_sqrt (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hd'.le))
  have hb2 : b^2 = T^2 * (2/5 + d) := Real.sq_sqrt (by positivity)
  refine ⟨a, b, ha, ?_, ?_, ?_⟩
  · nlinarith [mul_pos (sq_pos_of_pos hT) hd]
  · nlinarith [mul_pos (sq_pos_of_pos hT) (sub_pos.mpr hd')]
  · intro x
    rw [ha2, hb2]
    linear_combination T^4 * hd2

/-- Integrating the quartic against a concave density gives a nonpositive result.
The secant at its two positive roots makes the comparison pointwise. -/
private lemma upper_fourth (hT : 0 < T) (hc : ContinuousOn f (Icc 0 T))
    (hf : ConcaveOn ℝ (Icc 0 T) f) (h0 : (∫ x in (0 : ℝ)..T, f x) = 1)
    (h2 : (∫ x in (0 : ℝ)..T, x^2 * f x) = 1) :
    (∫ x in (0 : ℝ)..T, x^4 * f x) ≤ 12 / 5 - (6 - T^2)^2 / 15 := by
  let q (x : ℝ) := x^4 - 4 * T^2 / 5 * x^2 + T^4 / 15
  obtain ⟨a, b, ha, hab, hb, hq⟩ := roots hT
  let m := (f b - f a) / (b - a)
  let c := f a - m * a
  let g (x : ℝ) := m * x + c
  have haT : a ∈ Icc 0 T := ⟨ha, hab.le.trans hb⟩
  have hbT : b ∈ Icc 0 T := ⟨ha.trans hab.le, hb⟩
  have hfa : f a = m * a + c := by unfold c; ring
  have hfb : f b = m * b + c := by
    unfold c m
    field_simp [sub_ne_zero.mpr hab.ne']
    ring
  have hfg (x : ℝ) (hx : x ∈ Icc 0 T) : q x * f x ≤ q x * g x := by
    unfold q g
    rw [hq]
    have hl := compare_line hf haT hbT hab hfa hfb.ge hx
    rcases le_total x a with hxa | hax
    · exact mul_le_mul_of_nonneg_left (hl.1 hxa) (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ hx.1 hxa 2))
        (sub_nonpos.mpr (pow_le_pow_left₀ hx.1 (hxa.trans hab.le) 2)))
    have hax' := sub_nonneg.mpr (pow_le_pow_left₀ ha hax 2)
    rcases le_or_gt x b with hxb | hbx
    · exact mul_le_mul_of_nonpos_left (hl.2 hax hxb)
        (mul_nonpos_of_nonneg_of_nonpos hax' (sub_nonpos.mpr (pow_le_pow_left₀ hx.1 hxb 2)))
    · apply mul_le_mul_of_nonneg_left _ (mul_nonneg hax'
        (sub_nonneg.mpr (pow_le_pow_left₀ hbT.1 hbx.le 2)))
      have h := chord hf haT hx hab hbx
      rw [hfa, hfb] at h
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
      linarith only [h]
  have hcg : ContinuousOn g (Icc 0 T) := by unfold g; fun_prop
  have hline : (∫ x in (0 : ℝ)..T, q x * g x) = 0 := by
    unfold q
    rw [int_quartic hT.le hcg]
    unfold g
    rw [affine_moment, affine_moment, affine_mass]
    norm_num
    ring
  have h : (∫ x in (0 : ℝ)..T, q x * f x) ≤ 0 := by
    refine le_trans ?_ hline.le
    apply intervalIntegral.integral_mono_on hT.le _ _ hfg
    all_goals exact ContinuousOn.intervalIntegrable_of_Icc hT.le (by unfold q; fun_prop)
  unfold q at h
  rw [int_quartic hT.le hc, h0, h2] at h
  linarith

end MarginalDensity

open MarginalDensity in
/-- Equality in the upper support bound already forces the triangular law.
Only nonnegativity at the right endpoint is needed in addition to
continuity, concavity, and the two moment normalizations. -/
theorem marginal_density_triangular {T : ℝ} {f : ℝ → ℝ}
    (hT : 0 < T) (hc : ContinuousOn f (Icc 0 T)) (hf : ConcaveOn ℝ (Icc 0 T) f)
    (hn : 0 ≤ f T) (h0 : (∫ x in (0 : ℝ)..T, f x) = 1)
    (h2 : (∫ x in (0 : ℝ)..T, x^2 * f x) = 1) (h6 : T^2 = 6) :
    ∀ x ∈ Icc 0 T, f x = 2 * (T - x) / T^2 :=
  (upper_support hT hc hf hn h0 h2).2 h6

open MarginalDensity in
/-- One-dimensional part of Lemma A.1 for the density of the absolute coordinate.
At the largest possible fourth moment the whole density is triangular. -/
theorem marginal_density {T : ℝ} {f : ℝ → ℝ}
    (hT : 0 < T) (hc : ContinuousOn f (Icc 0 T)) (hf : ConcaveOn ℝ (Icc 0 T) f)
    (hn : ∀ x ∈ Icc 0 T, 0 ≤ f x) (hd : AntitoneOn f (Icc 0 T))
    (h0 : (∫ x in (0 : ℝ)..T, f x) = 1)
    (h2 : (∫ x in (0 : ℝ)..T, x^2 * f x) = 1) :
    3 ≤ T^2 ∧ T^2 ≤ 6 ∧ 9 / 5 ≤ (∫ x in (0 : ℝ)..T, x^4 * f x) ∧
    (∫ x in (0 : ℝ)..T, x^4 * f x) ≤ 12 / 5 - (6 - T^2)^2 / 15 ∧
    ((∫ x in (0 : ℝ)..T, x^4 * f x) = 12 / 5 →
      T^2 = 6 ∧ ∀ x ∈ Icc 0 T, f x = 2 * (T - x) / T^2) := by
  have h3 := lower_support hT hc hd h0 h2
  obtain ⟨h6, htri⟩ := upper_support hT hc hf (hn T ⟨hT.le, le_rfl⟩) h0 h2
  have h4 := upper_fourth hT hc hf h0 h2
  refine ⟨h3, h6, lower_fourth hT hc hn hd h0 h2 h3, h4, ?_⟩
  intro he
  have ht : T^2 = 6 := by nlinarith [sq_nonneg (6 - T^2)]
  exact ⟨ht, htri ht⟩

/-! Planar sections for Lemma A.1. In an orthonormal coordinate system,
`S` is the body, `T` the largest first coordinate and `H` the upper graph.
Central symmetry gives the lower graph as `-H (-x)`. -/

namespace MarginalProof
open Filter Topology

variable {S : Set (ℝ × ℝ)} {T : ℝ} {H : ℝ → ℝ}

private structure Sections (S : Set (ℝ × ℝ)) (T : ℝ) : Prop where
  compact : IsCompact S
  convex : Convex ℝ S
  symm : ∀ x y : ℝ, (x, y) ∈ S → (-x, -y) ∈ S
  supp : IsGreatest (Prod.fst '' S) T

private def Roof (S : Set (ℝ × ℝ)) (T : ℝ) (H : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (-T) T, IsGreatest {y | (x, y) ∈ S} (H x)

private def width (H : ℝ → ℝ) (x : ℝ) := H x + H (-x)

private lemma neg_mem {x : ℝ} (hx : x ∈ Icc (-T) T) : -x ∈ Icc (-T) T :=
  ⟨neg_le_neg hx.2, neg_le.mp hx.1⟩

private lemma Sections.support (h : Sections S T) {x y : ℝ} (hp : (x, y) ∈ S) :
    x ∈ Icc (-T) T := by
  have hn : -x ≤ T := h.supp.2 (mem_image_of_mem _ (h.symm x y hp))
  exact ⟨by linarith, h.supp.2 (mem_image_of_mem _ hp)⟩

private lemma Sections.exists_roof (h : Sections S T) : ∃ H, Roof S T H := by
  have hc : Convex ℝ (Prod.fst '' S) := h.convex.linear_image (LinearMap.fst ℝ ℝ ℝ)
  have hneg : -T ∈ Prod.fst '' S := by
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := h.supp.1
    exact mem_image_of_mem _ (h.symm x y hp)
  have hall (x : ℝ) (hx : x ∈ Icc (-T) T) :
      ∃ y, IsGreatest {z | (x, z) ∈ S} y := by
    have he : x ∈ Prod.fst '' S := hc.ordConnected.out hneg h.supp.1 hx
    have hcx := h.compact.inter_right (isClosed_eq continuous_fst (continuous_const (y := x)))
    obtain ⟨⟨a, b⟩, ⟨hp, ha⟩, hm⟩ :=
      hcx.exists_isMaxOn (by simpa [Set.Nonempty, mem_image] using he) continuous_snd.continuousOn
    change a = x at ha
    subst a
    exact ⟨b, hp, fun z hz => hm (a := (x, z)) ⟨hz, rfl⟩⟩
  choose! H hH using hall
  exact ⟨H, hH⟩

private lemma Sections.slice (h : Sections S T) (hH : Roof S T H)
    {x : ℝ} (hx : x ∈ Icc (-T) T) :
    {y | (x, y) ∈ S} = Icc (-H (-x)) (H x) := by
  have htop := hH x hx
  have hbot := hH (-x) (neg_mem hx)
  have hlow : (x, -H (-x)) ∈ S := by
    simpa using h.symm _ _ hbot.1
  have hc : Convex ℝ {y | (x, y) ∈ S} := by
    intro a ha b hb r s hr hs hrs
    have hm := h.convex (show (x, a) ∈ S from ha) (show (x, b) ∈ S from hb) hr hs hrs
    change (r • x + s • x, r • a + s • b) ∈ S at hm
    rw [← add_smul, hrs, one_smul] at hm
    exact hm
  refine Subset.antisymm ?_ (hc.ordConnected.out hlow htop.1)
  intro y hy
  exact ⟨neg_le.mp (hbot.2 (h.symm _ _ hy)), htop.2 hy⟩

private lemma Sections.width_nonneg (h : Sections S T) (hH : Roof S T H)
    {x : ℝ} (hx : x ∈ Icc (-T) T) : 0 ≤ width H x := by
  have hlo : H x ∈ Icc (-H (-x)) (H x) := h.slice hH hx ▸ (hH x hx).1
  unfold width
  linarith [hlo.1]

private lemma Sections.concave_roof (h : Sections S T) (hH : Roof S T H) :
    ConcaveOn ℝ (Icc (-T) T) H := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  exact (hH _ (convex_Icc _ _ hx hy ha hb hab)).2
    (h.convex (hH x hx).1 (hH y hy).1 ha hb hab)

private lemma width_even (H : ℝ → ℝ) (x : ℝ) : width H (-x) = width H x := by
  simp [width, add_comm]

private lemma Sections.concave_width (h : Sections S T) (hH : Roof S T H) :
    ConcaveOn ℝ (Icc (-T) T) (width H) := by
  have hc := h.concave_roof hH
  refine ⟨hc.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h1 := hc.2 hx hy ha hb hab
  have h2 := hc.2 (neg_mem hx) (neg_mem hy) ha hb hab
  simp only [smul_neg, ← neg_add] at h2
  unfold width
  simp only [smul_add]
  linarith only [h1, h2]

private lemma pos_mem {x : ℝ} (hx : x ∈ Icc 0 T) : x ∈ Icc (-T) T :=
  ⟨by linarith [hx.1, hx.2], hx.2⟩

private lemma Sections.antitone_width (h : Sections S T) (hH : Roof S T H) :
    AntitoneOn (width H) (Icc 0 T) := by
  intro x hx y hy hxy
  have hz : x ∈ segment ℝ (-y) y := by
    rw [segment_eq_Icc (by linarith [hy.1] : -y ≤ y)]
    exact ⟨by linarith [hx.1, hy.1], hxy⟩
  simpa only [width_even, min_self] using
    (h.concave_width hH).ge_on_segment (neg_mem (pos_mem hy)) (pos_mem hy) hz

/-- Project the compact part of the body above a fixed height. -/
private lemma Sections.roof_upper (h : Sections S T) (hH : Roof S T H)
    {x a : ℝ} (hx : x ∈ Icc (-T) T) (ha : H x < a) :
    ∀ᶠ z in 𝓝 x, z ∈ Icc (-T) T → H z < a := by
  let A := S ∩ {p : ℝ × ℝ | a ≤ p.2}
  have hA : IsCompact A := h.compact.inter_right (isClosed_le continuous_const continuous_snd)
  have hx' : x ∈ (Prod.fst '' A)ᶜ := by
    rintro ⟨⟨y, z⟩, ⟨hp, hz⟩, rfl⟩
    exact ha.not_ge (le_trans hz ((hH y hx).2 hp))
  filter_upwards [(hA.image continuous_fst).isClosed.isOpen_compl.mem_nhds hx'] with z hz
  intro hz'
  by_contra! hge
  exact hz ⟨(z, H z), ⟨(hH z hz').1, hge⟩, rfl⟩

private lemma Sections.continuous_width (h : Sections S T) (hH : Roof S T H)
    (hT : 0 < T) : ContinuousOn (width H) (Icc 0 T) := by
  intro x hx
  rcases hx.2.eq_or_lt with heq | hlt
  · subst x
    have he : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact ha.trans_le (h.antitone_width hH hz he hz.2)
    · intro a ha
      let ε := (a - width H T) / 2
      have heps : 0 < ε := by dsimp [ε]; linarith
      have hp := h.roof_upper hH (pos_mem he) (lt_add_of_pos_right (H T) heps)
      have hn := h.roof_upper hH (neg_mem (pos_mem he)) (lt_add_of_pos_right (H (-T)) heps)
      have hneg : Tendsto (fun z : ℝ => -z) (𝓝[Icc 0 T] T) (𝓝 (-T)) :=
        continuous_neg.continuousWithinAt
      filter_upwards [self_mem_nhdsWithin, hp.filter_mono nhdsWithin_le_nhds,
        hneg.eventually hn] with z hz hpz hnz
      have hi := hpz (pos_mem hz)
      have hj := hnz (neg_mem (pos_mem hz))
      dsimp [ε, width] at hi hj ⊢
      linarith only [hi, hj]
  · have hi := (h.concave_width hH).continuousOn_interior
    rw [interior_Icc] at hi
    exact (hi.continuousAt (Ioo_mem_nhds (by linarith [hx.1] : -T < x) hlt)).continuousWithinAt

private lemma integral_even (hT : 0 < T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (he : ∀ x, g (-x) = g x) :
    (∫ x in Icc (-T) T, g x) = 2 * ∫ x in (0 : ℝ)..T, g x := by
  have hn : ContinuousOn (fun x => g (-x)) (Icc (-T) 0) := by
    refine hg.comp continuous_neg.continuousOn ?_
    intro x hx
    exact ⟨neg_nonneg.mpr hx.2, neg_le.mp hx.1⟩
  simp_rw [he] at hn
  have hi := hn.intervalIntegrable_of_Icc (μ := volume) (neg_nonpos.mpr hT.le)
  have hj := hg.intervalIntegrable_of_Icc (μ := volume) hT.le
  have heq : (∫ x in (0 : ℝ)..T, g x) = ∫ x in (-T)..0, g x := by
    simpa only [he, neg_zero] using intervalIntegral.integral_comp_neg g (a := 0) (b := T)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    ← intervalIntegral.integral_add_adjacent_intervals hi hj, ← heq, two_mul]

private lemma Sections.integral (h : Sections S T) (hH : Roof S T H) (hT : 0 < T)
    {f : ℝ → ℝ} (hf : Continuous f) (he : ∀ x, f (-x) = f x) :
    (∫ p in S, f p.1) = 2 * ∫ x in (0 : ℝ)..T, f x * width H x := by
  classical
  let F := S.indicator (fun p => f p.1)
  have hi : Integrable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((hf.comp continuous_fst).continuousOn.integrableOn_compact h.compact).integrable_indicator
      h.compact.measurableSet
  have hout (x : ℝ) (hx : x ∉ Icc (-T) T) : (∫ y, F (x, y)) = 0 := by
    have h0 (y : ℝ) : F (x, y) = 0 :=
      indicator_of_notMem (fun hp => hx (h.support hp)) _
    simp [h0]
  calc
    _ = ∫ p, F p ∂(volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (integral_indicator h.compact.measurableSet).symm
    _ = ∫ x in Icc (-T) T, ∫ y, F (x, y) := by
      rw [integral_prod F hi, setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    _ = ∫ x in Icc (-T) T, f x * width H x := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      have hslice (y : ℝ) : F (x, y) =
          (Icc (-H (-x)) (H x)).indicator (fun _ => f x) y := by
        rw [← h.slice hH hx]
        simp only [F, indicator, mem_ofPred_eq]
      simp_rw [hslice]
      have hle : -H (-x) ≤ H x := by
        have hn := h.width_nonneg hH hx
        unfold width at hn
        linarith
      rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le hle,
        smul_eq_mul, sub_neg_eq_add, mul_comm]
      rfl
    _ = _ := integral_even hT (hf.continuousOn.mul (h.continuous_width hH hT))
      (fun x => by rw [he, width_even])

variable {K : Set Plane} {u : Plane}

private def perp (u : Plane) : Plane := ![-u 1, u 0]

private def coordinates (u : Plane) : Plane →ₗ[ℝ] ℝ × ℝ where
  toFun p := (dotProduct u p, dotProduct (perp u) p)
  map_add' x y := by simp only [dotProduct_add]; rfl
  map_smul' a x := by simp only [dotProduct_smul]; rfl

private lemma frame (hu : UnitDir u) : Frame u (perp u) := by
  refine ⟨hu, ?_, ?_⟩
  · simp [UnitDir, normSq, dotProduct, Fin.sum_univ_two, perp] at hu ⊢
    linarith
  · simp [dotProduct, Fin.sum_univ_two, perp]
    ring

private lemma coordinates_injective (hu : UnitDir u) : Function.Injective (coordinates u) := by
  intro p q h
  have h0 : dotProduct u p = dotProduct u q := congrArg Prod.fst h
  have h1 : dotProduct (perp u) p = dotProduct (perp u) q := congrArg Prod.snd h
  simp [perp, UnitDir, normSq, dotProduct, Fin.sum_univ_two] at h0 h1 hu
  funext i
  fin_cases i
  · change p 0 = q 0
    linear_combination u 0 * h0 - u 1 * h1 - (p 0 - q 0) * hu
  · change p 1 = q 1
    linear_combination u 1 * h0 + u 0 * h1 - (p 1 - q 1) * hu

private lemma coordinates_preserving (hu : UnitDir u) :
    MeasurePreserving (coordinates u) volume volume := by
  let A : Mat 2 := !![u 0, u 1; -(u 1), u 0]
  have hd : LinearMap.det A.mulVecLin = 1 := by
    rw [Matrix.det_mulVecLin, Matrix.det_fin_two]
    simp [A, UnitDir, normSq, dotProduct, Fin.sum_univ_two] at hu ⊢
    linarith
  have hm : MeasurePreserving A.mulVecLin volume volume := by
    refine ⟨A.mulVecLin.continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hd]; norm_num)]
    rw [hd]
    simp
  have he : (coordinates u : Plane → ℝ × ℝ) =
      MeasurableEquiv.finTwoArrow ∘ A.mulVecLin := by
    funext p
    change (dotProduct u p, dotProduct (perp u) p) = (A.mulVec p 0, A.mulVec p 1)
    simp [Matrix.mulVec, A, perp, dotProduct, Fin.sum_univ_two]
  rw [he]
  exact (volume_preserving_finTwoArrow ℝ).comp hm

private lemma sections_of_body (hK : Body K) (hs : IsGreatest (dotProduct u '' K) T) :
    Sections (coordinates u '' K) T := by
  refine ⟨hK.compact.image (coordinates u).continuous_of_finiteDimensional,
    hK.convex.linear_image _, ?_, ?_⟩
  · intro x y hp
    obtain ⟨p, hpk, hp⟩ := hp
    exact ⟨-p, (hK.symm p).mp hpk, by rw [map_neg, hp]; rfl⟩
  · rw [image_image]
    exact hs

private lemma coordinates_integral (hK : Body K) (hu : UnitDir u)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ p in K, f (dotProduct u p)) = ∫ p in coordinates u '' K, f p.1 := by
  have h := coordinates_preserving hu
  have hm := (hK.compact.image (coordinates u).continuous_of_finiteDimensional).measurableSet
  have he := setIntegral_map hm (hf.comp continuous_fst).aestronglyMeasurable
    h.measurable.aemeasurable (μ := volume)
  rw [h.map_eq, Set.preimage_image_eq _ (coordinates_injective hu)] at he
  exact he.symm

private lemma volume_pos (hK : Body K) : 0 < volume.real K :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hK.full).ne'
    hK.compact.measure_lt_top.ne

private lemma second (hK : Body K) (hI : cov K = 1) (hu : UnitDir u) :
    avg K (fun p => (dotProduct u p)^2) = 1 := by
  have h00 : avg K (fun p => p 0 * p 0) = 1 := by
    simpa [cov] using congrArg (fun A : Mat 2 => A 0 0) hI
  have h01 : avg K (fun p => p 0 * p 1) = 0 := by
    simpa [cov] using congrArg (fun A : Mat 2 => A 0 1) hI
  have h11 : avg K (fun p => p 1 * p 1) = 1 := by
    simpa [cov] using congrArg (fun A : Mat 2 => A 1 1) hI
  have hp (p : Plane) : (dotProduct u p)^2 =
      u 0 ^ 2 * (p 0 * p 0) + (2 * u 0 * u 1) * (p 0 * p 1) + u 1 ^ 2 * (p 1 * p 1) := by
    simp only [dotProduct, Fin.sum_univ_two]
    ring
  unfold avg at *
  simp_rw [hp]
  rw [integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul,
    add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc, h00, h01, h11]
  · simp only [UnitDir, normSq, dotProduct, Fin.sum_univ_two] at hu
    linarith
  all_goals exact ContinuousOn.integrableOn_compact hK.compact (by fun_prop)

private lemma support_pos (hK : Body K) (hI : cov K = 1) (hu : UnitDir u)
    (hs : IsGreatest (dotProduct u '' K) T) : 0 < T := by
  by_contra! ht
  have hz : (∫ p in K, (dotProduct u p)^2) = 0 := by
    have he : EqOn (fun p => (dotProduct u p)^2) (fun _ => (0 : ℝ)) K := by
      intro p hp
      have h1 : dotProduct u p ≤ T := hs.2 (mem_image_of_mem _ hp)
      have h2 : dotProduct u (-p) ≤ T := hs.2 (mem_image_of_mem _ ((hK.symm p).mp hp))
      rw [dotProduct_neg] at h2
      simp [show dotProduct u p = 0 by linarith]
    rw [setIntegral_congr_fun hK.compact.measurableSet he]
    simp
  have h := second hK hI hu
  rw [avg, hz, zero_div] at h
  exact zero_ne_one h

private def density (K : Set Plane) (H : ℝ → ℝ) (x : ℝ) :=
  2 / volume.real K * width H x

private lemma moment (hK : Body K) (hu : UnitDir u)
    (hs : IsGreatest (dotProduct u '' K) T)
    (hH : Roof (coordinates u '' K) T H) (hT : 0 < T)
    {f : ℝ → ℝ} (hf : Continuous f) (he : ∀ x, f (-x) = f x) :
    avg K (fun p => f (dotProduct u p)) = ∫ x in (0 : ℝ)..T, f x * density K H x := by
  unfold avg
  have hm (x : ℝ) : f x * density K H x = 2 / volume.real K * (f x * width H x) := by
    unfold density
    ring
  simp_rw [hm]
  rw [coordinates_integral hK hu hf, (sections_of_body hK hs).integral hH hT hf he,
    intervalIntegral.integral_const_mul]
  ring

/-- Apply the analytic lemma to the normalized widths, retaining the
pointwise equality needed for the rigidity argument. -/
private lemma bounds (hK : Body K) (hI : cov K = 1) (hu : UnitDir u)
    (hs : IsGreatest (dotProduct u '' K) T) (hH : Roof (coordinates u '' K) T H) :
    3 ≤ T^2 ∧ T^2 ≤ 6 ∧ 9 / 5 ≤ fourth K u ∧
    fourth K u ≤ 12 / 5 - (6 - T^2)^2 / 15 ∧
    (fourth K u = 12 / 5 → T^2 = 6 ∧ ∀ x ∈ Icc 0 T, density K H x = 2 * (T - x) / T^2) := by
  have hT := support_pos hK hI hu hs
  have h := sections_of_body hK hs
  have hvol := volume_pos hK
  have hscale : 0 ≤ 2 / volume.real K := by positivity
  have hc : ContinuousOn (density K H) (Icc 0 T) :=
    continuousOn_const.mul (h.continuous_width hH hT)
  have hf : ConcaveOn ℝ (Icc 0 T) (density K H) :=
    ((h.concave_width hH).subset (fun _ hx => pos_mem hx) (convex_Icc _ _)).smul hscale
  have hn (x : ℝ) (hx : x ∈ Icc 0 T) : 0 ≤ density K H x :=
    mul_nonneg hscale (h.width_nonneg hH (pos_mem hx))
  have hd : AntitoneOn (density K H) (Icc 0 T) :=
    fun _ hx _ hy hxy => mul_le_mul_of_nonneg_left (h.antitone_width hH hx hy hxy) hscale
  have h0 : (∫ x in (0 : ℝ)..T, density K H x) = 1 := by
    have hm := moment hK hu hs hH hT (f := fun _ => 1) continuous_const (fun _ => rfl)
    simp only [one_mul, avg, setIntegral_const, smul_eq_mul, mul_one, div_self hvol.ne'] at hm
    exact hm.symm
  have h2 : (∫ x in (0 : ℝ)..T, x^2 * density K H x) = 1 := by
    rw [← moment hK hu hs hH hT (f := fun x => x^2) (by fun_prop) (by simp), second hK hI hu]
  have h4 : fourth K u = ∫ x in (0 : ℝ)..T, x^4 * density K H x :=
    moment hK hu hs hH hT (f := fun x => x^4) (by fun_prop) (by intro x; ring)
  rw [h4]
  exact marginal_density hT hc hf hn hd h0 h2

private lemma unit_support (hK : Body K) (hI : cov K = 1) (hu : UnitDir u) :
    ∃ t : ℝ, IsGreatest (dotProduct u '' K) t ∧ 0 < t ∧ 3 ≤ t^2 ∧ t^2 ≤ 6 := by
  have hc : Continuous (fun p => dotProduct u p) := by
    simp only [dotProduct, Fin.sum_univ_two]
    fun_prop
  obtain ⟨t, hs⟩ := (hK.compact.image hc).exists_isGreatest
    ((hK.full.mono interior_subset).image _)
  obtain ⟨H, hH⟩ := (sections_of_body hK hs).exists_roof
  have hb := bounds hK hI hu hs hH
  exact ⟨t, hs, support_pos hK hI hu hs, hb.1, hb.2.1⟩

/-- Rescale the support estimate in arbitrary directions of the coordinate plane. -/
private lemma coord_support (hK : Body K) (hI : cov K = 1) (hu : UnitDir u)
    {a b : ℝ} (hab : 0 < a^2 + b^2) :
    ∃ M : ℝ, 0 < M ∧ 3 * (a^2 + b^2) ≤ M^2 ∧ M^2 ≤ 6 * (a^2 + b^2) ∧
      (∀ x y : ℝ, (x, y) ∈ coordinates u '' K → a * x + b * y ≤ M) ∧
      ∃ x y : ℝ, (x, y) ∈ coordinates u '' K ∧ a * x + b * y = M := by
  let r := √(a^2 + b^2)
  let w := a • u + b • perp u
  have hr : 0 < r := Real.sqrt_pos_of_pos hab
  have hr2 : r^2 = a^2 + b^2 := Real.sq_sqrt hab.le
  have hframe := frame hu
  have hw : normSq w = a^2 + b^2 := by
    have h1 : dotProduct u u = 1 := hu
    have h2 : dotProduct (perp u) (perp u) = 1 := hframe.2.1
    have h3 : dotProduct u (perp u) = 0 := hframe.2.2
    have h4 : dotProduct (perp u) u = 0 := by rw [dotProduct_comm, h3]
    simp only [normSq, w, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, h1, h2, h3, h4]
    ring
  have hw' : UnitDir (r⁻¹ • w) := by
    unfold UnitDir normSq
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    change r⁻¹ * (r⁻¹ * normSq w) = 1
    rw [hw, ← hr2]
    field_simp
  obtain ⟨t, ht, ht0, ht3, ht6⟩ := unit_support hK hI hw'
  have hd (p : Plane) : a * (coordinates u p).1 + b * (coordinates u p).2 =
      dotProduct (r⁻¹ • w) p * r := by
    simp only [smul_dotProduct, smul_eq_mul, w, add_dotProduct]
    change a * dotProduct u p + b * dotProduct (perp u) p = _
    field_simp
  refine ⟨t * r, mul_pos ht0 hr, ?_, ?_, ?_, ?_⟩
  · rw [mul_pow, hr2]
    exact mul_le_mul_of_nonneg_right ht3 hab.le
  · rw [mul_pow, hr2]
    exact mul_le_mul_of_nonneg_right ht6 hab.le
  · intro x y hp
    obtain ⟨p, hpk, he⟩ := hp
    have h := hd p
    rw [he] at h
    exact h.trans_le (mul_le_mul_of_nonneg_right (ht.2 (mem_image_of_mem _ hpk)) hr.le)
  · obtain ⟨p, hp, he⟩ := ht.1
    exact ⟨_, _, mem_image_of_mem _ hp, (hd p).trans (by rw [he])⟩

private lemma radius_bound (hK : Body K) (hI : cov K = 1) (hu : UnitDir u)
    (x y : ℝ) (hp : (x, y) ∈ coordinates u '' K) : x^2 + y^2 ≤ 6 := by
  by_contra! h
  have hpos : 0 < x^2 + y^2 := by linarith
  obtain ⟨M, _, _, h6, hm, _⟩ := coord_support hK hI hu hpos
  have hl : x^2 + y^2 ≤ M := by linarith [hm x y hp]
  have hq := (pow_le_pow_left₀ hpos.le hl 2).trans h6
  nlinarith [mul_pos hpos (sub_pos.mpr h)]

/-- When both end sections are on the axis, the two chords from the
central section give lower bounds for the upper graph. The triangular
width forces both chord inequalities to be equalities. -/
private lemma Sections.roof_eq (h : Sections S T) (hH : Roof S T H)
    (hT : 0 < T) (hp : H T = 0) (hn : H (-T) = 0)
    (htri : ∀ x ∈ Icc 0 T, T * width H x = (T - x) * width H 0)
    {x : ℝ} (hx : x ∈ Icc (-T) T) :
    T * H x = H 0 * (T - |x|) := by
  have he (z : ℝ) (hz : z ∈ Icc 0 T) :
      T * H z = H 0 * (T - z) ∧ T * H (-z) = H 0 * (T - z) := by
    rcases hz.1.eq_or_lt with hz0 | hz0
    · subst z
      simp [mul_comm]
    rcases hz.2.eq_or_lt with hzT | hzT
    · subst z
      simp [hp, hn]
    have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT.le, hT.le⟩
    have h1 : T ∈ Icc (-T) T := ⟨by linarith, le_rfl⟩
    have hc := (h.concave_roof hH).neg
    have hright := hc.secant_mono_aux1 h0 h1 hz0 hzT
    have hleft := hc.secant_mono_aux1 (neg_mem h1) h0 (neg_lt_neg hzT) (neg_lt_zero.mpr hz0)
    have heq := htri z hz
    simp only [width, neg_zero, Pi.neg_apply, hp, hn] at hright hleft heq
    constructor <;> linarith only [hright, hleft, heq]
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0]
    exact (he x ⟨hx0, hx.2⟩).1
  · rw [abs_of_nonpos hx0]
    simpa only [neg_neg] using (he (-x) ⟨neg_nonneg.mpr hx0, (neg_mem hx).2⟩).2

private lemma triangular_width (hK : Body K) (hT : 0 < T)
    (htri : ∀ x ∈ Icc 0 T, density K H x = 2 * (T - x) / T^2) :
    ∀ x ∈ Icc 0 T, T * width H x = (T - x) * width H 0 := by
  intro x hx
  have h0 := htri 0 ⟨le_rfl, hT.le⟩
  have hx' := htri x hx
  unfold density at h0 hx'
  have hv := volume_pos hK
  apply mul_left_cancel₀ (show 2 / volume.real K ≠ 0 by positivity)
  linear_combination T * hx' - (T - x) * h0

private lemma Sections.mem_iff (h : Sections S T) (hH : Roof S T H)
    (hT : 0 < T) (he : ∀ x ∈ Icc (-T) T, T * H x = H 0 * (T - |x|))
    {x y : ℝ} (hx : x ∈ Icc (-T) T) :
    (x, y) ∈ S ↔ T * |y| ≤ H 0 * (T - |x|) := by
  have hn := he (-x) (neg_mem hx)
  rw [abs_neg, ← he x hx] at hn
  have hs := mul_left_cancel₀ hT.ne' hn
  change y ∈ {z | (x, z) ∈ S} ↔ _
  rw [h.slice hH hx, hs, ← he x hx, mul_le_mul_iff_right₀ hT, abs_le]
  rfl

/-- For a body with semidiagonals T and r, the functional r x + T y
is bounded by r T. Its support lower bound forces r ≥ T when T² = 6. -/
private lemma central_radius (hK : Body K) (hI : cov K = 1) (hu : UnitDir u)
    (h : Sections (coordinates u '' K) T) (hH : Roof (coordinates u '' K) T H)
    (hT : 0 < T) (h6 : T^2 = 6) (he : ∀ x ∈ Icc (-T) T, T * H x = H 0 * (T - |x|)) :
    H 0 = T := by
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT.le, hT.le⟩
  have hr : 0 ≤ H 0 := by
    have hw := h.width_nonneg hH h0
    simp only [width, neg_zero] at hw
    linarith
  have hr6 := radius_bound hK hI hu 0 (H 0) (hH 0 h0).1
  have hpos : 0 < (H 0)^2 + T^2 := by positivity
  obtain ⟨M, hm, h3, _, _, x, y, hp, hM⟩ := coord_support hK hI hu hpos
  have hy := (h.mem_iff hH hT he (h.support hp)).mp hp
  have hm' : M ≤ H 0 * T := by
    linarith only [hM, hy, mul_le_mul_of_nonneg_left (le_abs_self x) hr,
      mul_le_mul_of_nonneg_left (le_abs_self y) hT.le]
  have hlow := h3.trans (pow_le_pow_left₀ hm.le hm' 2)
  rw [mul_pow, h6] at hlow
  nlinarith

private lemma diamond (hK : Body K) (hI : cov K = 1) (hu : UnitDir u)
    (h : Sections (coordinates u '' K) T) (hH : Roof (coordinates u '' K) T H)
    (hT : 0 < T) (h6 : T^2 = 6)
    (htri : ∀ x ∈ Icc 0 T, density K H x = 2 * (T - x) / T^2) :
    K = Diamond u (perp u) T := by
  have h1 : T ∈ Icc (-T) T := ⟨by linarith, le_rfl⟩
  have hp : H T = 0 := by
    nlinarith [radius_bound hK hI hu T (H T) (hH T h1).1]
  have hn : H (-T) = 0 := by
    nlinarith [radius_bound hK hI hu (-T) (H (-T)) (hH (-T) (neg_mem h1)).1]
  have he (x : ℝ) (hx : x ∈ Icc (-T) T) : T * H x = H 0 * (T - |x|) :=
    h.roof_eq hH hT hp hn (triangular_width hK hT htri) hx
  have hr := central_radius hK hI hu h hH hT h6 he
  have hxy (x y : ℝ) : (x, y) ∈ coordinates u '' K ↔ |x| + |y| ≤ T := by
    by_cases hx : x ∈ Icc (-T) T
    · rw [h.mem_iff hH hT he hx, hr, mul_le_mul_iff_right₀ hT]
      constructor <;> intro hle <;> linarith only [hle]
    · constructor
      · exact fun hm => (hx (h.support hm)).elim
      · intro hle
        exact (hx (abs_le.mp (by linarith [abs_nonneg y] : |x| ≤ T))).elim
  ext p
  have hm : p ∈ K ↔ coordinates u p ∈ coordinates u '' K := by
    change p ∈ K ↔ p ∈ coordinates u ⁻¹' (coordinates u '' K)
    rw [Set.preimage_image_eq _ (coordinates_injective hu)]
  exact hm.trans (hxy _ _)

end MarginalProof

open MarginalProof in
/-- Lemma A.1, including the equality case with the prescribed diagonal. -/
theorem marginal : Marginal := by
  intro K hK hI u hu T hs
  have h := sections_of_body hK hs
  obtain ⟨H, hH⟩ := h.exists_roof
  obtain ⟨h3, h6, hlo, hhi, he⟩ := bounds hK hI hu hs hH
  refine ⟨h3, h6, hlo, hhi, ?_⟩
  intro heq
  obtain ⟨ht, htri⟩ := he heq
  have hT := support_pos hK hI hu hs
  exact ⟨perp u, T, frame hu, hT, diamond hK hI hu h hH hT ht htri⟩

end Segments
