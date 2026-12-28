-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PolarDefs
public import Segments.Uniform

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace GraphMoment

variable {S : Set Plane} {g : ℝ → ℝ}

def Strip (S : Set Plane) (g : ℝ → ℝ) : Prop :=
  ∀ p : Plane, p ∈ S ↔ p 0 ∈ Icc (-1 : ℝ) 1 ∧ p 1 ∈ Icc (-g (-(p 0))) (g (p 0))

theorem integrate (hS : IsCompact S) (hs : Strip S g)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    (∫ p in S, f (p 0) (p 1)) =
      ∫ x in Icc (-1 : ℝ) 1, ∫ y in Icc (-g (-x)) (g x), f x y := by
  classical
  let e : Plane ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let U := e '' S
  have hu : IsCompact U := hS.image (show Continuous e from
    (continuous_apply 0).prodMk (continuous_apply 1))
  have hmem (x y : ℝ) : (x,y) ∈ U ↔ x ∈ Icc (-1 : ℝ) 1 ∧ y ∈ Icc (-g (-x)) (g x) := by
    have hex : (x,y) ∈ U ↔ e.symm (x,y) ∈ S := by
      constructor
      · rintro ⟨p,hp,he⟩
        rwa [← he, e.symm_apply_apply]
      · exact fun h => ⟨_, h, e.apply_symm_apply _⟩
    exact hex.trans (hs (e.symm (x,y)))
  let F := U.indicator (Function.uncurry f)
  have hi : Integrable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hf.continuousOn.integrableOn_compact hu).integrable_indicator hu.measurableSet
  have hout (x : ℝ) (hx : x ∉ Icc (-1 : ℝ) 1) : (∫ y, F (x,y)) = 0 := by
    have hz (y : ℝ) : F (x,y) = 0 :=
      indicator_of_notMem (fun hp => hx ((hmem x y).mp hp).1) _
    simp [hz]
  calc
    _ = ∫ p in U, Function.uncurry f p :=
      ((volume_preserving_finTwoArrow ℝ).setIntegral_image_emb e.measurableEmbedding
        (Function.uncurry f) S).symm
    _ = ∫ p, F p ∂volume.prod volume := by
      rw [← Measure.volume_eq_prod]
      exact (integral_indicator hu.measurableSet).symm
    _ = ∫ x in Icc (-1 : ℝ) 1, ∫ y, F (x,y) := by
      rw [integral_prod F hi, setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      have hslice (y : ℝ) : F (x,y) = (Icc (-g (-x)) (g x)).indicator (f x) y := by
        simp only [F, indicator, hmem, hx, true_and, Function.uncurry_apply_pair]
        split_ifs <;> rfl
      simp_rw [hslice]
      exact integral_indicator measurableSet_Icc

private theorem reflect (f : ℝ → ℝ) :
    (∫ x in Icc (-1 : ℝ) 1, f (-x)) = ∫ x in Icc (-1 : ℝ) 1, f x := by
  have h : (-1 : ℝ) ≤ 1 := by norm_num
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h, ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_comp_neg, neg_neg]

theorem monomial (hS : IsCompact S) (hs : Strip S g)
    (hc : ContinuousOn g (Icc (-1 : ℝ) 1)) (hn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ g x)
    (i j : ℕ) (hp : (-1:ℝ)^i = (-1:ℝ)^j) :
    (∫ p in S, p 0 ^ i * p 1 ^ j) =
    2 * (∫ x in Icc (-1 : ℝ) 1, x^i * g x ^ (j+1)) / (j+1 : ℝ) := by
  let f (x : ℝ) := x^i * g x ^ (j+1)
  have negI : MapsTo (fun x => -x) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) :=
    fun _ hx => ⟨neg_le_neg hx.2, neg_le.mp hx.1⟩
  have hf : ContinuousOn f (Icc (-1 : ℝ) 1) := (continuousOn_id.pow i).mul (hc.pow _)
  have hf' : ContinuousOn (fun x => f (-x)) (Icc (-1 : ℝ) 1) :=
    hf.comp continuous_neg.continuousOn negI
  rw [integrate hS hs (f := fun x y => x^i * y^j) (by unfold Function.uncurry; fun_prop)]
  calc
    _ = ∫ x in Icc (-1 : ℝ) 1, (f x + f (-x)) / (j+1 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      have hle : -g (-x) ≤ g x := (neg_nonpos.mpr (hn _ (negI hx))).trans (hn _ hx)
      dsimp only
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
        integral_pow]
      unfold f
      rw [neg_pow, neg_pow x, hp, pow_succ (-1 : ℝ)]
      ring
    _ = _ := by
      rw [integral_div, integral_add (hf.integrableOn_compact isCompact_Icc)
        (hf'.integrableOn_compact isCompact_Icc), reflect f, two_mul]

theorem area (hS : IsCompact S) (hs : Strip S g)
    (hc : ContinuousOn g (Icc (-1 : ℝ) 1)) (hn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ g x) :
    volume.real S = 2 * polarM1 0 g := by
  simpa [polarM1] using monomial hS hs hc hn 0 0 rfl

end GraphMoment

end Segments
