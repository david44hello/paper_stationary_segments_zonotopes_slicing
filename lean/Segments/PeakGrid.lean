-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PairGrid

@[expose] public section
noncomputable section
namespace Segments
namespace Peak

set_option autoImplicit false

open Set MeasureTheory

/-- Round towards +∞ on the grid of multiples of 10⁻¹⁴. -/
def rounded (x : ℝ) : ℝ := (⌈100000000000000 * x⌉ : ℝ) / 100000000000000

theorem le_rounded (x : ℝ) : x ≤ rounded x := by
  rw [rounded, le_div_iff₀ (by norm_num), mul_comm]
  exact Int.le_ceil _

namespace Grid

/-- The σ grid is increasing and the q grid is decreasing. -/
def q (i : ℕ) : ℝ := Pair.Q 4 (i / 8192 : ℝ)

/-- Magnitude before the sign and the factor 1/3 on the last term. -/
def atom (k i : ℕ) : ℝ :=
  Pair.Phi 4 (q i) * ((1 - q (i+1)) ^ k - (1 - q i) ^ k)

/-- Coefficient j in cell i, as in the binomial formula of §9. -/
def contribution (j i : ℕ) : ℝ :=
  (-1 : ℝ)^j * (Nat.choose 2 j : ℝ) * atom (j+1) i / (j + 1 : ℝ)

theorem contribution_zero (i : ℕ) : contribution 0 i = atom 1 i := by
  norm_num [contribution]

theorem contribution_one (i : ℕ) : contribution 1 i = -atom 2 i := by
  norm_num [contribution, Nat.choose]
  ring

theorem contribution_two (i : ℕ) : contribution 2 i = atom 3 i / 3 := by
  norm_num [contribution]

variable {i : ℕ}

theorem grid_mem (hi : i ≤ 8192) : (i / 8192 : ℝ) ∈ Icc 0 1 := by
  refine ⟨by positivity, (div_le_one (by norm_num : (0 : ℝ) < 8192)).mpr ?_⟩
  exact_mod_cast hi

theorem q_step (hi : i < 8192) : q (i+1) < q i :=
  Pair.Q_strictAntiOn 4 (grid_mem hi.le) (grid_mem (Nat.succ_le_of_lt hi))
    (div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self i)) (by norm_num))

theorem contribution_one_neg (hi : i < 8192) : contribution 1 i < 0 := by
  have hx : q i ∈ Icc 0 1 := Pair.Q_mem 4 (grid_mem hi.le)
  have hy : q (i+1) ∈ Icc 0 1 := Pair.Q_mem 4 (grid_mem hi)
  have hp := (Pair.Phi_nonneg (by decide : 0 < 4) hy).trans_lt
    (Pair.Phi_strictMonoOn (by decide) hy hx (q_step hi))
  rw [contribution_one, neg_lt_zero, atom]
  exact mul_pos hp (sub_pos.mpr (pow_lt_pow_left₀
    (sub_lt_sub_left (q_step hi) 1) (sub_nonneg.mpr hx.2) (by decide)))

private theorem integral_weight (z a b : ℝ) :
    (∫ x in a..b, (1 - z * (1 - x)) ^ 2) =
      ((1 - a) - (1 - b)) - ((1 - a)^2 - (1 - b)^2) * z +
        ((1 - a)^3 - (1 - b)^3) / 3 * z^2 := by
  let F (x : ℝ) := x + z * (1 - x)^2 - z^2 / 3 * (1 - x)^3
  have hd (x : ℝ) : HasDerivAt F ((1 - z * (1 - x)) ^ 2) x := by
    have h := (hasDerivAt_id' x).const_sub 1
    unfold F
    convert ((hasDerivAt_id' x).add ((h.pow 2).const_mul z)).sub
      ((h.pow 3).const_mul (z^2 / 3)) using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold F
  ring

/-- First majorize Φ, keeping the full nonnegative square as weight.
Expansion is performed only after that inequality. -/
theorem cell_bound (hi : i < 8192) (z : ℝ) :
    (∫ x in q (i+1)..q i, Pair.kernel 4 x * (1 - z * (1 - x)) ^ 2) ≤
      atom 1 i + (-atom 2 i) * z + atom 3 i / 3 * z^2 := by
  have hw : Continuous (fun x : ℝ => (1 - z * (1 - x)) ^ 2) := by fun_prop
  calc
    _ ≤ ∫ x in q (i+1)..q i, Pair.kernel 4 (q i) * (1 - z * (1 - x)) ^ 2 :=
      intervalIntegral.integral_mono_on (q_step hi).le
        (((Pair.kernel_continuous (by decide : 0 < 4)).mul hw).intervalIntegrable _ _)
        ((continuous_const.mul hw).intervalIntegrable _ _)
        (fun _ hx => mul_le_mul_of_nonneg_right (Pair.kernel_mono (by decide) hx.2)
          (sq_nonneg _))
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_weight,
        Pair.kernel_eq 4 (show q i ∈ Icc 0 1 from Pair.Q_mem 4 (grid_mem hi.le))]
      unfold atom
      ring

/-- Signed rounding is applied to each cell after integration. -/
theorem integral_le_grid {z : ℝ} (hz : 0 ≤ z) :
    (∫ x in Icc 0 1, Pair.Phi 4 x * (1 - z * (1 - x)) ^ 2) ≤
      ∑ i ∈ Finset.range 8192, (rounded (atom 1 i) + rounded (-atom 2 i) * z +
        rounded (atom 3 i / 3) * z^2) := by
  let g (x : ℝ) := Pair.kernel 4 x * (1 - z * (1 - x)) ^ 2
  have hg : Continuous g :=
    (Pair.kernel_continuous (by decide : 0 < 4)).mul (by fun_prop)
  have he : (∫ x in Icc 0 1, Pair.Phi 4 x * (1 - z * (1 - x)) ^ 2) =
      ∫ x in (0 : ℝ)..1, g x := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    simp only [g, Pair.kernel_eq 4 hx]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := q) (n := 8192) (μ := volume) (fun _ _ => hg.intervalIntegrable _ _)
  have h₀ : q 0 = 1 := by simp [q, Pair.Q_zero]
  have h₁ : q 8192 = 0 := by norm_num [q, Pair.Q_one]
  rw [h₀, h₁] at hsum
  rw [he, intervalIntegral.integral_symm, ← hsum, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [← intervalIntegral.integral_symm]
  refine (cell_bound (Finset.mem_range.mp hi) z).trans ?_
  exact add_le_add (add_le_add (le_rounded _)
    (mul_le_mul_of_nonneg_right (le_rounded _) hz))
    (mul_le_mul_of_nonneg_right (le_rounded _) (sq_nonneg z))

end Grid
end Peak
end Segments
