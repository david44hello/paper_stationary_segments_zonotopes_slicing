-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PolarDefs

@[expose] public section
noncomputable section
namespace Segments

open Set MeasureTheory

/-! Appendix A. Finite interpolation by positive sums of tents gives a family
of closed constraints on finite measures. The constraint at zero bounds
the mass uniformly, so compactness gives a single representing measure. -/

@[simp] theorem tent_neg_one (x : ℝ) : tent (-1) x = (1 - x) / 2 := by
  simp [tent]

@[simp] theorem tent_one (x : ℝ) : tent 1 x = (1 + x) / 2 := by
  norm_num [tent]

theorem tent_of_le {s x : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (h : x ≤ s) :
    tent s x = (1 + x) / (1 + s) := by
  rw [tent, ite_eq_right (ne_of_gt hs.1), ite_eq_right (ne_of_lt hs.2), min_eq_left]
  exact (div_le_div_iff₀ (by linarith [hs.1]) (by linarith [hs.2])).2 (by linarith)

theorem tent_of_ge {s x : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (h : s ≤ x) :
    tent s x = (1 - x) / (1 - s) := by
  rw [tent, ite_eq_right (ne_of_gt hs.1), ite_eq_right (ne_of_lt hs.2), min_eq_right]
  exact (div_le_div_iff₀ (by linarith [hs.2]) (by linarith [hs.1])).2 (by linarith)

theorem continuous_tent (s : ℝ) : Continuous (tent s) := by
  unfold tent
  split_ifs <;> fun_prop

theorem measurable_tent : Measurable (fun p : ℝ × ℝ => tent p.1 p.2) := by
  unfold tent
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (by fun_prop) (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (by fun_prop) (by fun_prop))

theorem measurable_tent_left (x : ℝ) : Measurable (fun s => tent s x) :=
  measurable_tent.comp (measurable_id.prodMk measurable_const)

/-- At interior abscissae the test function is continuous even at the extreme knots. -/
theorem continuousOn_tent_left {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ContinuousOn (fun s => tent s x) (Icc (-1 : ℝ) 1) := by
  have h : Continuous (fun s : ℝ =>
      if s ≤ x then (1 - x) / (1 - s) else (1 + x) / (1 + s)) := by
    refine continuous_if_le continuous_id continuous_const ?_ ?_ ?_
    · refine continuousOn_const.div (by fun_prop) ?_
      intro s hs
      change s ≤ x at hs
      linarith [hx.2]
    · refine continuousOn_const.div (by fun_prop) ?_
      intro s hs
      change x ≤ s at hs
      linarith [hx.1]
    · intro s hs
      change s = x at hs
      subst s
      rw [div_self (by linarith [hx.2] : 1 - x ≠ 0),
        div_self (by linarith [hx.1] : 1 + x ≠ 0)]
  apply h.continuousOn.congr
  intro s hs
  dsimp only
  rcases hs.1.eq_or_lt with h₁ | h₁
  · subst s
    rw [tent_neg_one, ite_eq_left hx.1.le]
    ring
  rcases hs.2.eq_or_lt with h₂ | h₂
  · subst s
    rw [tent_one, ite_eq_right (not_le.mpr hx.2)]
    ring
  split_ifs with he
  · exact tent_of_ge ⟨h₁, h₂⟩ he
  · exact tent_of_le ⟨h₁, h₂⟩ (le_of_not_ge he)

theorem tent_mem_Icc {s x : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hx : x ∈ Icc (-1 : ℝ) 1) :
    tent s x ∈ Icc (0 : ℝ) 1 := by
  rcases hs.1.eq_or_lt with h₁ | h₁
  · subst s
    rw [tent_neg_one]
    constructor <;> linarith [hx.1, hx.2]
  rcases hs.2.eq_or_lt with h₂ | h₂
  · subst s
    rw [tent_one]
    constructor <;> linarith [hx.1, hx.2]
  rcases le_total x s with h | h
  · rw [tent_of_le ⟨h₁, h₂⟩ h]
    exact ⟨div_nonneg (by linarith [hx.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩
  · rw [tent_of_ge ⟨h₁, h₂⟩ h]
    exact ⟨div_nonneg (by linarith [hx.2]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩

theorem half_le_tent_zero {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    1 / 2 ≤ tent s 0 := by
  rcases hs.1.eq_or_lt with h₁ | h₁
  · subst s
    simp
  rcases hs.2.eq_or_lt with h₂ | h₂
  · subst s
    simp
  rw [tent, ite_eq_right (ne_of_gt h₁), ite_eq_right (ne_of_lt h₂), le_min_iff]
  constructor <;> apply (le_div_iff₀ (by linarith)).2 <;> linarith

/-- A slope drop of one at `s` is implemented by this tent and a correction
to the coefficient of the right endpoint. -/
theorem tent_slope_drop {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (x : ℝ) :
    (1 - s ^ 2) / 2 * tent s x = (1 - s) * tent 1 x - max 0 (x - s) := by
  rw [tent_one]
  rcases le_total x s with h | h
  · rw [tent_of_le hs h, max_eq_left (sub_nonpos.mpr h)]
    have hne : 1 + s ≠ 0 := by linarith [hs.1]
    field_simp
    ring
  · rw [tent_of_ge hs h, max_eq_right (sub_nonneg.mpr h)]
    have hne : 1 - s ≠ 0 := by linarith [hs.2]
    field_simp
    ring

section Interpolation

local notation "K" => Icc (-1 : ℝ) 1
local notation "U" => Ioo (-1 : ℝ) 1

private def tentValue (μ : FiniteMeasure K) (x : ℝ) : ℝ :=
  ∫ s : K, tent s x ∂μ

private def tentAtom (s : K) (w : ℝ) : FiniteMeasure K :=
  ⟨w.toNNReal • Measure.dirac s, by infer_instance⟩

private lemma tentValue_atom (s : K) {w : ℝ} (hw : 0 ≤ w) (x : ℝ) :
    tentValue (tentAtom s w) x = w * tent s x := by
  change (∫ t : K, tent t x ∂(w.toNNReal • Measure.dirac s)) = _
  rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, Real.coe_toNNReal _ hw]
  rfl

private lemma tent_integrable_subtype (μ : FiniteMeasure K) {x : ℝ} (hx : x ∈ U) :
    Integrable (fun s : K => tent s x) (μ : Measure K) := by
  have hc : Continuous (fun s : K => tent s x) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_tent_left hx)
  exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)

private lemma tentValue_add_atom (μ : FiniteMeasure K) (s : K) {w x : ℝ}
    (hw : 0 ≤ w) (hx : x ∈ U) :
    tentValue (μ + tentAtom s w) x = tentValue μ x + w * tent s x := by
  rw [← tentValue_atom s hw]
  unfold tentValue
  rw [FiniteMeasure.toMeasure_add, integral_add_measure (tent_integrable_subtype _ hx)
    (tent_integrable_subtype _ hx)]

private def secant (g : ℝ → ℝ) (p t : ℝ) := (g t - g p) / (t - p)

private lemma secant_mul (g : ℝ → ℝ) {p t : ℝ} (h : p < t) :
    secant g p t * (t - p) = g t - g p :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')

/-- The interpolant up to `t`, continued by the last secant. The coefficient
of the right endpoint records the value of this continuation at one. -/
private def partialTent (g : ℝ → ℝ) (μ : FiniteMeasure K) (p t x : ℝ) :=
  tentValue μ x + (g t + secant g p t * (1 - t)) * tent 1 x

private lemma partialTent_insert (g : ℝ → ℝ) (μ : FiniteMeasure K) {p s t x : ℝ}
    (hs : s ∈ U) (hst : s < t) (hx : x ∈ U) (hd : secant g s t ≤ secant g p s) :
    partialTent g (μ + tentAtom ⟨s, Ioo_subset_Icc_self hs⟩
        ((secant g p s - secant g s t) * ((1 - s ^ 2) / 2))) s t x =
      partialTent g μ p s x - (secant g p s - secant g s t) * max 0 (x - s) := by
  have hw : 0 ≤ (1 - s ^ 2) / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.2.le) (show 0 ≤ 1 + s by linarith [hs.1])]
  unfold partialTent
  rw [tentValue_add_atom _ _ (mul_nonneg (sub_nonneg.mpr hd) hw) hx, mul_assoc,
    tent_slope_drop hs]
  linear_combination -tent 1 x * secant_mul g hst

/-- Induct over the knots below `t`. When `s` is the largest such knot,
extend the interpolant ending at `s` by changing its last slope to the
secant from `s` to `t`. Concavity makes the new atom nonnegative. -/
private lemma partialTent_exists {g : ℝ → ℝ} (hg : ConcaveOn ℝ K g) (h₀ : 0 ≤ g (-1))
    (A : Finset ℝ) {t : ℝ} (ht : t ∈ Ioc (-1 : ℝ) 1)
    (hA : ∀ x ∈ A, x ∈ Ioo (-1 : ℝ) t) :
    ∃ (μ : FiniteMeasure K) (p : ℝ), p ∈ K ∧ p < t ∧
      (∀ x ∈ A, partialTent g μ p t x = g x) ∧
      ∀ x ∈ U, t ≤ x → partialTent g μ p t x = g t + secant g p t * (x - t) := by
  induction A using Finset.induction_on_max generalizing t with
  | empty =>
    refine ⟨tentAtom ⟨-1, by norm_num⟩ (g (-1)), -1, by norm_num, ht.1, by simp, ?_⟩
    intro x _ _
    rw [partialTent, tentValue_atom _ h₀, tent_one]
    dsimp only
    rw [tent_neg_one]
    linear_combination (1 - x) / 2 * secant_mul g ht.1
  | insert s A hmax ih =>
    obtain ⟨h₁, hst⟩ := hA s (Finset.mem_insert_self _ _)
    have hs : s ∈ U := ⟨h₁, hst.trans_le ht.2⟩
    obtain ⟨μ, p, hp, hps, heq, htail⟩ := ih (t := s) ⟨h₁, hs.2.le⟩
      (fun x hx => ⟨(hA x (Finset.mem_insert_of_mem hx)).1, hmax x hx⟩)
    have hd : secant g s t ≤ secant g p s :=
      hg.slope_anti_adjacent hp ⟨ht.1.le, ht.2⟩ hps hst
    refine ⟨μ + tentAtom ⟨s, Ioo_subset_Icc_self hs⟩
      ((secant g p s - secant g s t) * ((1 - s ^ 2) / 2)),
      s, Ioo_subset_Icc_self hs, hst, ?_, ?_⟩
    · intro x hx
      have hx' : x ∈ U := ⟨(hA x hx).1, (hA x hx).2.trans_le ht.2⟩
      rw [partialTent_insert g μ hs hst hx' hd]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [htail x hx' le_rfl]
      · rw [max_eq_left (sub_nonpos.mpr (hmax x hx).le), mul_zero, sub_zero, heq x hx]
    · intro x hx htx
      have hsx := hst.le.trans htx
      rw [partialTent_insert g μ hs hst hx hd, htail x hx hsx,
        max_eq_right (sub_nonneg.mpr hsx)]
      linear_combination secant_mul g hst

/-- Interpolation at an arbitrary finite set of interior abscissae. -/
private lemma tent_finite_interpolation {g : ℝ → ℝ} (hg : ConcaveOn ℝ K g)
    (h₀ : 0 ≤ g (-1)) (h₁ : 0 ≤ g 1) (A : Finset ℝ) (hA : ∀ x ∈ A, x ∈ U) :
    ∃ μ : FiniteMeasure K, ∀ x ∈ A, tentValue μ x = g x := by
  obtain ⟨μ, p, _, _, heq, _⟩ :=
    partialTent_exists hg h₀ A (t := 1) (by norm_num) hA
  refine ⟨μ + tentAtom ⟨1, by norm_num⟩ (g 1), fun x hx => ?_⟩
  rw [tentValue_add_atom μ _ h₁ (hA x hx)]
  simpa only [partialTent, sub_self, mul_zero, add_zero] using heq x hx

private lemma tent_mass_bound (μ : FiniteMeasure K) :
    (μ.mass : ℝ) ≤ 2 * tentValue μ 0 := by
  have h : (∫ _ : K, (1 / 2 : ℝ) ∂μ) ≤ tentValue μ 0 :=
    integral_mono (integrable_const _) (tent_integrable_subtype μ (by norm_num))
      (fun s => half_le_tent_zero s.property)
  rw [integral_const, FiniteMeasure.measureReal_eq_coe_coeFn, smul_eq_mul] at h
  unfold FiniteMeasure.mass
  linarith

/-- Every finite family of interpolation constraints, including the one at
zero, can be met inside the same weakly compact set of finite measures. -/
private lemma tent_all_constraints {g : ℝ → ℝ} (hg : ConcaveOn ℝ K g)
    (h₀ : 0 ≤ g (-1)) (h₁ : 0 ≤ g 1) :
    ∃ μ : FiniteMeasure K, ∀ x ∈ U, tentValue μ x = g x := by
  let C := (2 * g 0).toNNReal
  let F : U → Set (FiniteMeasure K) := fun x => {μ | tentValue μ x = g x}
  have hclosed (x : U) : IsClosed (F x) := by
    have hc : Continuous (fun s : K => tent s x) :=
      continuousOn_iff_continuous_domRestrict.mp (continuousOn_tent_left x.property)
    exact isClosed_eq (FiniteMeasure.continuous_integral_of_continuous_of_compactSpace hc)
      continuous_const
  have hcompact := isCompact_setOfPred_finiteMeasure_le_of_compactSpace K C
  have hfinite (A : Finset U) :
      ({μ : FiniteMeasure K | μ.mass ≤ C} ∩ ⋂ x ∈ A, F x).Nonempty := by
    let B : Finset ℝ := insert 0 (A.image Subtype.val)
    have hB : ∀ x ∈ B, x ∈ U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · norm_num
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact y.property
    obtain ⟨μ, heq⟩ := tent_finite_interpolation hg h₀ h₁ B hB
    refine ⟨μ, ?_, mem_iInter₂.mpr (fun x hx => heq x ?_)⟩
    · have hm := tent_mass_bound μ
      rw [heq 0 (Finset.mem_insert_self _ _)] at hm
      exact NNReal.coe_le_coe.mp (hm.trans (Real.le_coe_toNNReal _))
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hx)
  obtain ⟨μ, _, hm⟩ := hcompact.inter_iInter_nonempty F hclosed hfinite
  exact ⟨μ, fun x hx => mem_iInter.mp hm ⟨x, hx⟩⟩

/-- The interior representation in Appendix A. Only the endpoint values
need to be assumed nonnegative. Continuity at the endpoints is unnecessary
for this statement. -/
theorem exists_tent_measure_Ioo {g : ℝ → ℝ} (hg : ConcaveOn ℝ K g)
    (h₀ : 0 ≤ g (-1)) (h₁ : 0 ≤ g 1) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν (Icc (-1 : ℝ) 1)ᶜ = 0 ∧
      ∀ x ∈ Ioo (-1 : ℝ) 1, g x = ∫ s, tent s x ∂ν := by
  obtain ⟨μ, hm⟩ := tent_all_constraints hg h₀ h₁
  refine ⟨(μ : Measure K).map Subtype.val, by infer_instance, ?_, ?_⟩
  · rw [Measure.map_apply measurable_subtypeVal measurableSet_Icc.compl]
    simp
  · intro x hx
    rw [integral_map measurable_subtypeVal.aemeasurable
      (measurable_tent_left x).aestronglyMeasurable]
    exact (hm x hx).symm

end Interpolation

theorem integrable_tent_left {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Icc (-1 : ℝ) 1)ᶜ = 0) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    Integrable (fun s => tent s x) ν := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_tent_left x).aestronglyMeasurable ?_
  filter_upwards [mem_ae_iff.mpr hν] with s hs
  obtain ⟨h₀, h₁⟩ := tent_mem_Icc hs hx
  rwa [Real.norm_eq_abs, abs_of_nonneg h₀]

/-- A mixture is continuous up to both endpoints, by domination in the
abscissa variable. -/
theorem continuousOn_integral_tent {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Icc (-1 : ℝ) 1)ᶜ = 0) :
    ContinuousOn (fun x => ∫ s, tent s x ∂ν) (Icc (-1 : ℝ) 1) := by
  refine continuousOn_of_dominated (bound := fun _ => 1)
    (fun x _ => (measurable_tent_left x).aestronglyMeasurable) ?_
    (integrable_const _) (Filter.Eventually.of_forall fun s => (continuous_tent s).continuousOn)
  intro x hx
  filter_upwards [mem_ae_iff.mpr hν] with s hs
  obtain ⟨h₀, h₁⟩ := tent_mem_Icc hs hx
  rwa [Real.norm_eq_abs, abs_of_nonneg h₀]

/-- For a continuous nonnegative concave graph the representation extends
to the entire closed interval. -/
theorem exists_tent_measure {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc (-1 : ℝ) 1) g)
    (hc : ContinuousOn g (Icc (-1 : ℝ) 1)) (hn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ g x) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν (Icc (-1 : ℝ) 1)ᶜ = 0 ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, g x = ∫ s, tent s x ∂ν := by
  obtain ⟨ν, hfin, hν, h⟩ :=
    exists_tent_measure_Ioo hg (hn _ (by norm_num)) (hn _ (by norm_num))
  refine ⟨ν, hfin, hν, ?_⟩
  have heq : EqOn g (fun x => ∫ s, tent s x ∂ν) (Ioo (-1 : ℝ) 1) := fun _ hx => h _ hx
  exact fun _ hx => heq.of_subset_closure hc (continuousOn_integral_tent hν)
    Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]) hx

end Segments
