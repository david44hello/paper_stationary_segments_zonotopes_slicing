-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section
namespace Segments

set_option autoImplicit false

namespace Hermite

-- Logarithm truncations for the paper’s endpoints and the explicit left side.
open Set

/-- Taylor polynomial of degree n for -log(1-t), with the zero constant omitted. -/
def logSeries (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, t ^ (i + 1) / ((i : ℝ) + 1)

private def error (n : ℕ) (t : ℝ) : ℝ :=
  logSeries n t + Real.log (1 - t)

private theorem error_zero (n : ℕ) : error n 0 = 0 := by
  simp [error, logSeries]

private theorem hasDerivAt_error (n : ℕ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (error n) (-(t ^ n) / (1 - t)) t := by
  have hp := sub_pos.mpr ht
  induction n with
  | zero =>
    unfold error logSeries
    simpa using ((hasDerivAt_id' t).const_sub 1).log hp.ne'
  | succ n ih =>
    have he : error (n + 1) = fun x => error n x + x ^ (n + 1) / ((n : ℝ) + 1) := by
      ext x
      simp only [error, logSeries, Finset.sum_range_succ]
      ring
    rw [he]
    have hd := (hasDerivAt_pow (n + 1) t).div_const ((n : ℝ) + 1)
    have hc := ih.fun_add hd
    rw [Nat.cast_succ, mul_div_cancel_left₀ _ (Nat.cast_add_one_pos n).ne',
      Nat.add_sub_cancel] at hc
    convert hc using 1
    rw [pow_succ]
    field_simp
    ring

private theorem increasing {f g : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hd : ∀ t ∈ Icc x y, HasDerivAt f (g t) t) (hs : ∀ t ∈ Icc x y, 0 ≤ g t) :
    f x ≤ f y := by
  have hm : MonotoneOn f (Icc x y) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y) (f' := g)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hs t (interior_subset ht))
  exact hm (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy

private theorem decreasing {f g : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hd : ∀ t ∈ Icc x y, HasDerivAt f (g t) t) (hs : ∀ t ∈ Icc x y, g t ≤ 0) :
    f y ≤ f x := by
  exact neg_le_neg_iff.mp (increasing (f := fun t => -f t) (g := fun t => -g t) hxy
    (fun t ht => (hd t ht).neg) (fun t ht => neg_nonneg.mpr (hs t ht)))

variable {r a : ℝ}

/-- Upper truncation for log(1-r), in particular for n = 10. -/
theorem log_one_sub_upper (n : ℕ) (hr : 0 ≤ r) (hr1 : r < 1) :
    Real.log (1 - r) ≤ -logSeries n r := by
  have h := decreasing (f := error n) (g := fun t => -(t ^ n) / (1 - t)) hr
    (fun _ ht => hasDerivAt_error n (ht.2.trans_lt hr1))
    (fun _ ht => div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (pow_nonneg ht.1 _)) (sub_nonneg.mpr (ht.2.trans hr1.le)))
  rw [error_zero, error] at h
  linarith only [h]

/-- Even-degree truncation for log(1+a) from below, including degree eight. -/
theorem log_one_add_lower {n : ℕ} (hn : Even n) (ha : 0 ≤ a) :
    -logSeries n (-a) ≤ Real.log (1 + a) := by
  have h := decreasing (f := error n) (g := fun t => -(t ^ n) / (1 - t)) (neg_nonpos.mpr ha)
    (fun _ ht => hasDerivAt_error n (ht.2.trans_lt zero_lt_one))
    (fun _ ht => div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (hn.pow_nonneg _)) (sub_nonneg.mpr (ht.2.trans zero_le_one)))
  rw [error_zero, error, sub_neg_eq_add] at h
  linarith only [h]

/-- Odd-degree truncation for log(1+a) from above, including degree seven. -/
theorem log_one_add_upper {n : ℕ} (hn : Odd n) (ha : 0 ≤ a) :
    Real.log (1 + a) ≤ -logSeries n (-a) := by
  have h := increasing (f := error n) (g := fun t => -(t ^ n) / (1 - t)) (neg_nonpos.mpr ha)
    (fun _ ht => hasDerivAt_error n (ht.2.trans_lt zero_lt_one))
    (fun _ ht => div_nonneg
      (neg_nonneg.mpr (hn.pow_nonpos_iff.mpr ht.2)) (sub_nonneg.mpr (ht.2.trans zero_le_one)))
  rw [error_zero, error, sub_neg_eq_add] at h
  linarith only [h]

/-- C₀ from the sufficient condition immediately preceding the inverse eigenvalue tests. -/
def C₀ (t : ℝ) : ℝ :=
  (∑ i ∈ Finset.range 7, t ^ i / ((i : ℝ) + 2)) + t ^ 7 / (9 * (1 - t))

private def upperGap (t : ℝ) : ℝ := error 8 t + t ^ 9 / (9 * (1 - t))

private theorem hasDerivAt_upperGap {t : ℝ} (ht : t < 1) :
    HasDerivAt upperGap (t ^ 9 / (9 * (1 - t) ^ 2)) t := by
  have hp := sub_pos.mpr ht
  have hi := hasDerivAt_id' t
  convert (hasDerivAt_error 8 ht).add ((hi.fun_pow 9).div
    ((hi.const_sub 1).const_mul 9) (by dsimp; positivity)) using 1
  · rfl
  norm_num
  field_simp
  ring

theorem neg_log_one_sub_le (hr : 0 ≤ r) (hr1 : r < 1) :
    -Real.log (1 - r) ≤ r + r ^ 2 * C₀ r := by
  have h := increasing (f := upperGap) (g := fun t => t ^ 9 / (9 * (1 - t) ^ 2)) hr
    (fun _ ht => hasDerivAt_upperGap (ht.2.trans_lt hr1))
    (fun _ ht => div_nonneg (pow_nonneg ht.1 _) (by positivity))
  have he : upperGap r = r + r ^ 2 * C₀ r + Real.log (1 - r) := by
    norm_num [upperGap, error, C₀, logSeries, Finset.sum_range_succ]
    ring
  rw [he, show upperGap 0 = 0 by simp [upperGap, error_zero]] at h
  linarith only [h]

/-- The left side of (sufficient), denoted G_* in the paper. -/
def G (β y x u e : ℝ) : ℝ := (β - 1) * y / x + u * e - y ^ 2 * C₀ (x * y)

/-- The lower bound on the trace and the explicit log estimate give the first comparison for G_*. -/
theorem G_le {β y x u e ell z : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hu : 0 < u)
    (hu' : u = 1 - x * y) (hz : z = x ^ 2)
    (hL : β * y + u * x * e ≤ ell / x) :
    G β y x u e ≤ (ell + Real.log u) / z := by
  have hlog : -Real.log u ≤ x * y + (x * y) ^ 2 * C₀ (x * y) := by
    rw [hu']
    exact neg_log_one_sub_le (mul_nonneg hx.le hy) (by linarith)
  have hell := (le_div_iff₀ hx).mp hL
  rw [hz, le_div_iff₀ (by positivity : 0 < x ^ 2), G]
  have he : (β - 1) * y / x * x ^ 2 = (β - 1) * y * x := by field_simp
  rw [sub_mul, add_mul, he]
  linarith only [hlog, hell]

end Hermite
end Segments
