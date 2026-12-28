-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.GammaIntegral
public import Segments.Inputs.Published
public import Segments.High

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped Pointwise Topology
namespace Segments
set_option autoImplicit false

namespace GammaDilation

variable {n : ℕ} {K : Set (Vec n)} {c : ℝ}

private theorem factor_pos (hK : Body K) (hc : 0 < c) :
    0 < c ^ n / (n.factorial * volume.real K) := by
  have hv := hK.vol_pos
  positivity

theorem density_pos (hK : Body K) (hc : 0 < c) (x : Vec n) : 0 < density K c x :=
  mul_pos (Real.exp_pos _) (factor_pos hK hc)

theorem density_continuous (hK : Body K) (c : ℝ) : Continuous (density K c) :=
  (Real.continuous_exp.comp
    (continuous_const.mul (continuous_gauge hK.convex (origin hK))).neg).mul continuous_const

theorem density_even (hK : Body K) (c : ℝ) (x : Vec n) :
    density K c (-x) = density K c x := by
  rw [density, density, gauge_neg (fun y hy => (hK.symm y).mp hy)]

theorem log_concave (hK : Body K) (hc : 0 < c) :
    ConcaveOn ℝ {x | 0 < density K c x} (fun x => Real.log (density K c x)) := by
  have hl (x : Vec n) : Real.log (density K c x) =
      -(c * gauge K x) + Real.log (c ^ n / (n.factorial * volume.real K)) := by
    rw [density, Real.log_mul (Real.exp_pos _).ne' (factor_pos hK hc).ne', Real.log_exp]
  have hs : {x | 0 < density K c x} = univ := Set.eq_univ_of_forall (density_pos hK hc)
  rw [hs]
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hg := gauge_add_le hK.convex (absorbent_nhds_zero (origin hK)) (a • x) (b • y)
  rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul] at hg
  simp only [hl, smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hg hc.le,
    congrArg (fun r => r * Real.log (c ^ n / (n.factorial * volume.real K))) hab]

theorem mass (hK : Body K) (hc : 0 < c) : (∫ x, density K c x) = 1 := by
  have hm := (moment (d := 0) hK hc (fun _ => 1) continuous_const
    (fun _ _ _ => by simp)).2
  have hf : (0 : ℝ) < n.factorial := by positivity
  simpa [avg, setIntegral_const, div_self hf.ne', div_self hK.vol_pos.ne'] using hm

/-- Dividing the gamma multiplier by this number gives it second moment one. -/
def scale (n : ℕ) : ℝ := Real.sqrt (((n : ℝ) + 1) * (n + 2))

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

private theorem scale_sq (n : ℕ) : scale n ^ 2 = ((n : ℝ) + 1) * (n + 2) :=
  Real.sq_sqrt (by positivity)

private theorem ratio_two (n : ℕ) :
    ((n + 2).factorial : ℝ) / (n.factorial * scale n ^ 2) = 1 := by
  rw [scale_sq, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hf : (0 : ℝ) < n.factorial := by positivity
  field_simp
  ring

private theorem ratio_four (n : ℕ) :
    High.q n * (((n + 4).factorial : ℝ) / (n.factorial * scale n ^ 4)) = 1 := by
  have h4 : scale n ^ 4 = (((n : ℝ) + 1) * (n + 2)) ^ 2 := by
    rw [← scale_sq, ← pow_mul]
  rw [h4, High.q, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hf : (0 : ℝ) < n.factorial := by positivity
  field_simp
  ring

theorem second (hK : Body K) (P : Vec n → ℝ) (hP : Continuous P)
    (hom : ∀ r : ℝ, 0 < r → ∀ x, P (r • x) = r ^ 2 * P x) :
    Integrable (fun x => P x * density K (scale n) x) ∧
      (∫ x, P x * density K (scale n) x) = avg K P := by
  simpa only [ratio_two, one_mul] using moment hK (scale_pos n) P hP hom

theorem entries (hK : Body K) (hi : cov K = 1) (i j : Fin n) :
    (∫ x, x i * x j * density K (scale n) x) = if i = j then (1 : ℝ) else 0 := by
  have h := (second hK (fun x => x i * x j) (by fun_prop)
    (fun r _ x => by simp only [Pi.smul_apply, smul_eq_mul]; ring)).2
  rw [h]
  change cov K i j = _
  rw [hi, Matrix.one_apply]

private theorem quad_sum (N : Mat n) (x : Vec n) :
    quad N x = ∑ i, ∑ j, N i j * (x i * x j) := by
  simp only [quad, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm (x _)]

private theorem quad_cont (N : Mat n) : Continuous (quad N) := by
  simp_rw [show quad N = _ from funext (quad_sum N)]
  fun_prop

private theorem quad_scale (N : Mat n) (r : ℝ) (_ : 0 < r) (x : Vec n) :
    quad N (r • x) = r ^ 2 * quad N x := by
  rw [quad, quad, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, sq, mul_assoc]

private theorem avg_sum (hK : Body K) (P : Fin n → Vec n → ℝ) (hP : ∀ i, Continuous (P i)) :
    avg K (fun x => ∑ i, P i x) = ∑ i, avg K (P i) := by
  unfold avg
  rw [integral_finsetSum _ (fun i _ => (hP i).continuousOn.integrableOn_compact hK.compact),
    Finset.sum_div]

theorem mean (hK : Body K) (hi : cov K = 1) (N : Mat n) :
    avg K (quad N) = N.trace := by
  have h (i j : Fin n) : avg K (fun x => N i j * (x i * x j)) =
      N i j * (if i = j then (1 : ℝ) else 0) := by
    rw [avg, integral_const_mul, mul_div_assoc]
    change N i j * cov K i j = _
    rw [hi, Matrix.one_apply]
  rw [funext (quad_sum N), avg_sum hK (fun i x => ∑ j, N i j * (x i * x j)) (by intros; fun_prop)]
  have hi' (i : Fin n) : avg K (fun x => ∑ j, N i j * (x i * x j)) = N i i := by
    rw [avg_sum hK (fun j x => N i j * (x i * x j)) (by intros; fun_prop)]
    simp [h]
  simp_rw [hi']
  rfl

/-- The quadratic first moment is fixed while the second is scaled by 1/q. -/
theorem quad_moments (hK : Body K) (hi : cov K = 1) (N : Mat n) :
    Integrable (fun x => quad N x * density K (scale n) x) ∧
    Integrable (fun x => quad N x ^ 2 * density K (scale n) x) ∧
    (∫ x, quad N x * density K (scale n) x) = N.trace ∧
    High.q n * (∫ x, quad N x ^ 2 * density K (scale n) x) =
      avg K (fun x => quad N x ^ 2) := by
  obtain ⟨hi₂, h₂⟩ := second hK (quad N) (quad_cont N) (quad_scale N)
  obtain ⟨hi₄, h₄⟩ := moment (d := 4) hK (scale_pos n) (fun x => quad N x ^ 2)
    ((quad_cont N).pow 2) (fun r hr x => by rw [quad_scale N r hr, mul_pow, ← pow_mul])
  refine ⟨hi₂, hi₄, h₂.trans (mean hK hi N), ?_⟩
  rw [h₄, ← mul_assoc, ratio_four, one_mul]

private theorem centered {f g : Vec n → ℝ} {m : ℝ}
    (hf : (∫ x, f x) = 1) (hg : Integrable (fun x => g x * f x))
    (hg₂ : Integrable (fun x => g x ^ 2 * f x)) (hm : (∫ x, g x * f x) = m) :
    (∫ x, (g x - ∫ y, g y * f y) ^ 2 * f x) = (∫ x, g x ^ 2 * f x) - m ^ 2 := by
  have hi := Integrable.of_integral_ne_zero (hf.trans_ne one_ne_zero)
  have he (x : Vec n) : (g x - m) ^ 2 * f x =
      g x ^ 2 * f x - (2 * m) * (g x * f x) + m ^ 2 * f x := by ring
  have hs : Integrable (fun x => g x ^ 2 * f x - (2 * m) * (g x * f x)) :=
    hg₂.sub (hg.const_mul (2 * m))
  rw [hm, funext he, integral_add hs (hi.const_mul (m ^ 2)),
    integral_sub hg₂ (hg.const_mul (2 * m)), integral_const_mul, integral_const_mul, hm, hf]
  ring

theorem scaled_variance (hK : Body K) (hi : cov K = 1) (N : Mat n) :
    High.q n * (∫ x, (quad N x - ∫ y, quad N y * density K (scale n) y) ^ 2 *
      density K (scale n) x) = variance K (quad N) + High.μ n * N.trace ^ 2 := by
  obtain ⟨hi₂, hi₄, h₂, h₄⟩ := quad_moments hK hi N
  rw [centered (mass hK (scale_pos n)) hi₂ hi₄ h₂, mul_sub, h₄, variance, mean hK hi, High.μ]
  ring

end GammaDilation

open GammaDilation

/-- Section 2, equation (var). Apply the published bound to the isotropic
gamma dilation and transfer it back to the uniform law. -/
theorem uniform_variance (hp : Published.VarianceBound) {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Vec n)} (hK : Body K) (hi : cov K = 1) (N : Mat n) (hN : N.IsSymm) :
    variance K (quad N) ≤ High.K n * (N * N).trace - High.μ n * N.trace ^ 2 := by
  have hc := scale_pos n
  have h := hp hn (density K (scale n)) (fun x => (density_pos hK hc x).le)
    (density_continuous hK _).upperSemicontinuous (density_even hK _)
    (log_concave hK hc) (mass hK hc) (entries hK hi) N hN
  have hq : 0 ≤ High.q n := by unfold High.q; positivity
  have bound := mul_le_mul_of_nonneg_left h hq
  rw [scaled_variance hK hi N] at bound
  rw [le_sub_iff_add_le, High.K, mul_comm (549 / 100 : ℝ), mul_assoc]
  exact bound

end Segments
