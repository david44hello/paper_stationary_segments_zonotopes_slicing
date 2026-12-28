-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.HermiteScalar
public import Segments.HermiteRolle
public import Segments.HermiteLog

@[expose] public section
noncomputable section
namespace Segments

set_option autoImplicit false

namespace Hermite

-- The quadratic majorant and its sum over inverse eigenvalues.
open Set

variable {r a b q A B D : ℝ} {h : ℕ}

/-- Leading coefficient fixed by the double contact and the right endpoint. -/
def leading (b r a : ℝ) : ℝ :=
  (F b r - F b (-a)) / (r + a) ^ 2 - F' b (-a) / (r + a)

/-- The exact interpolant before allowing the coefficient to increase. -/
def interpolant (b r a : ℝ) : ℝ → ℝ :=
  quadratic (F b (-a)) (F' b (-a)) (leading b r a) (-a)

theorem interpolant_at_r (b : ℝ) (hr : 0 < r) (ha : 0 ≤ a) :
    interpolant b r a r = F b r := by
  unfold interpolant quadratic leading
  rw [sub_neg_eq_add]
  field_simp
  ring

theorem interpolant_at_neg (b r a : ℝ) : interpolant b r a (-a) = F b (-a) :=
  quadratic_at_node _ _ _ _

theorem deriv_interpolant_at_neg (b r a : ℝ) :
    deriv (interpolant b r a) (-a) = F' b (-a) :=
  deriv_quadratic_at_node _ _ _ _

/-- Exact remainder on the entire interval, including q = -a and q = r. -/
theorem remainder (b : ℝ) (hr : 0 < r) (hr1 : r < 1) (ha : 0 ≤ a) (har : a ≤ r)
    (hq : |q| ≤ r) :
    ∃ w ∈ Ioo (-r) r, F b q - interpolant b r a q =
      (q + a) ^ 2 * (q - r) * F''' b w / 6 := by
  have ht : -a ∈ Ico (-r) r := ⟨neg_le_neg har, by linarith⟩
  have hx : q ∈ Icc (-r) r := abs_le.mp hq
  have he := quadratic_remainder (f := F b) (f₁ := F' b) (f₂ := F'' b) (f₃ := F''' b)
    (A := leading b r a) (fun _ hw => hasDerivAt_F b (hw.2.trans_lt hr1))
    (fun _ hw => hasDerivAt_F' b (hw.2.trans_lt hr1))
    (fun _ hw => hasDerivAt_F'' b (hw.2.trans_lt hr1)) ht hx (interpolant_at_r b hr ha)
  simpa only [sub_neg_eq_add, interpolant] using he

theorem remainder_nonpos (hr : 0 < r) (hr1 : r < 1) (ha : 0 ≤ a) (har : a ≤ r)
    (hb : b ≤ (2 + r) * (1 - r) ^ 2 / (6 * (1 + r))) (hq : |q| ≤ r) :
    F b q - interpolant b r a q ≤ 0 := by
  obtain ⟨w, hw, he⟩ := remainder b hr hr1 ha har hq
  rw [he]
  have hd := F'''_nonneg hr hr1 hb (abs_le.mpr ⟨hw.1.le, hw.2.le⟩)
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (abs_le.mp hq).2)) hd)
    (by norm_num)

/-- Increasing A raises the interpolant by a nonnegative multiple of (q + a)². -/
theorem majorant (hr : 0 < r) (hr1 : r < 1) (ha : 0 ≤ a) (har : a ≤ r)
    (hb : b ≤ (2 + r) * (1 - r) ^ 2 / (6 * (1 + r)))
    (hA : leading b r a ≤ A) (hB : B = F' b (-a) + 2 * a * A) (hq : |q| ≤ r) :
    F b q ≤ A * q ^ 2 + B * q + (F b (-a) + a * F' b (-a) + a ^ 2 * A) := by
  calc
    _ ≤ interpolant b r a q := sub_nonpos.mp (remainder_nonpos hr hr1 ha har hb hq)
    _ ≤ quadratic (F b (-a)) (F' b (-a)) A (-a) q := by
      unfold interpolant quadratic
      exact add_le_add_right (mul_le_mul_of_nonneg_right hA (sq_nonneg _)) _
    _ = _ := by rw [hB, quadratic]; ring

theorem node_bounds (hh : 2 ≤ h) (hr : 0 < r) :
    0 ≤ r / (h : ℝ) ∧ r / (h : ℝ) ≤ r := by
  have h1 : 1 ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
  exact ⟨div_nonneg hr.le (by linarith), div_le_self hr.le h1⟩

/-- The sum before using the determinant to eliminate the linear term. -/
theorem sum_majorant (hh : 2 ≤ h) (hr : 0 < r) (hr1 : r < 1) (ha : a = r / h)
    (hb : b ≤ (2 + r) * (1 - r) ^ 2 / (6 * (1 + r)))
    (hA : leading b r a ≤ A) (hB : B = F' b (-a) + 2 * a * A)
    (hD : h * (F b (-a) + a * F' b (-a) + a ^ 2 * A) ≤ D)
    {v : Fin h → ℝ} (hv : ∀ i, |v i| ≤ r) :
    ∑ i, F b (v i) ≤ A * ∑ i, v i ^ 2 + B * ∑ i, v i + D := by
  obtain ⟨ha₀, har⟩ : 0 ≤ a ∧ a ≤ r := ha.symm ▸ node_bounds hh hr
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => majorant hr hr1 ha₀ har hb hA hB (hv i))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  exact he.trans (by gcongr)

/-- Summing the separate logarithm estimate gives the trace penalty. -/
theorem sum_log_lower (hr : 0 < r) (hr1 : r < 1)
    {v : Fin h → ℝ} (hv : ∀ i, |v i| ≤ r) :
    ∑ i, v i + (∑ i, v i ^ 2) / (2 * (1 + r)) ≤ -∑ i, Real.log (1 - v i) := by
  rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i _ => log_lower hr hr1 (hv i)

/-! ### Endpoint estimates used to choose A and D in the paper -/

/-- Only the logarithm is truncated. The rational part of F is unchanged. -/
def truncatedF (n : ℕ) (b q : ℝ) : ℝ :=
  q / (1 - q) - logSeries n q - b * (q / (1 - q)) ^ 2

/-- The respective degrees for the right endpoint, lower left value and upper left value. -/
theorem endpoint_bounds (b : ℝ) (hr : 0 < r) (hr1 : r < 1) (ha : 0 ≤ a) :
    F b r ≤ truncatedF 10 b r ∧
    truncatedF 8 b (-a) ≤ F b (-a) ∧ F b (-a) ≤ truncatedF 7 b (-a) := by
  unfold F truncatedF
  rw [sub_neg_eq_add]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [log_one_sub_upper 10 hr.le hr1]
  · linarith only [log_one_add_lower (show Even 8 by decide) ha]
  · linarith only [log_one_add_upper (show Odd 7 by decide) ha]

/-- Sufficient rational inequalities for the two coefficient premises of the majorant. -/
theorem coefficients_of_truncations (hr : 0 < r) (hr1 : r < 1) (ha : 0 ≤ a)
    (hA : (truncatedF 10 b r - truncatedF 8 b (-a)) / (r + a) ^ 2 -
      F' b (-a) / (r + a) ≤ A)
    (hD : h * (truncatedF 7 b (-a) + a * F' b (-a) + a ^ 2 * A) ≤ D) :
    leading b r a ≤ A ∧ h * (F b (-a) + a * F' b (-a) + a ^ 2 * A) ≤ D := by
  obtain ⟨hu, hl, hv⟩ := endpoint_bounds b hr hr1 ha
  refine ⟨le_trans ?_ hA, le_trans ?_ hD⟩
  · unfold leading
    gcongr
  · gcongr

end Hermite
end Segments
