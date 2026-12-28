-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.CapModel

@[expose] public section
noncomputable section
namespace Segments

set_option autoImplicit false

namespace Cap

-- The reciprocal moment and its rational upper bound.
open Set

section Formulas
variable {K : Type*} [Field K]

/-- The bracket from polynomial division in (inverse), with n = h - 1. -/
def inverseBracket (n : ℕ) (q c L : K) : K :=
  q ^ n * L - ∑ i ∈ Finset.Icc 1 n, q ^ (n - i) * ((1 - (1 - c) ^ i) / (i : K))

/-- The right side of (inverse), with p standing for P h c and L for the logarithm. -/
def inverseRHS (h : ℕ) (p c d D L : K) : K :=
  (h : K) * (c * p) / D * inverseBracket (h - 1) (1 + d * (c * p) / D) c L +
    (1 - c) ^ h * p / (D + d * p) - 1

/-- The twelve odd powers and geometric tail in (atanh), bounding twice atanh r. -/
def atanh12 (r : K) : K :=
  2 * (∑ i ∈ Finset.range 12, r ^ (2 * i + 1) / (2 * (i : K) + 1)) +
    2 * r ^ 25 / (25 * (1 - r ^ 2))

/-- The numerical bound with p supplied separately for exact evaluation. -/
def W12OfP (h : ℕ) (p c d D : K) : K :=
  inverseRHS h p c d D (atanh12 (D / (D + 2 * d * p)))

end Formulas

/-- The paper's W₁₂, including the cutoff atom. -/
def W12 (h : ℕ) (c d D : ℝ) : ℝ := W12OfP h (P h c) c d D

private theorem inverseBracket_succ (n : ℕ) (q c L : ℝ) :
    inverseBracket (n + 1) q c L =
      q * inverseBracket n q c L - (1 - (1 - c) ^ (n + 1)) / ((n : ℝ) + 1) := by
  unfold inverseBracket
  rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, one_mul,
    Nat.cast_succ, pow_succ' q n, mul_sub, Finset.mul_sum, ← sub_sub, mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := (Finset.mem_Icc.mp hi).2
  rw [show n + 1 - i = n - i + 1 by omega, pow_succ', mul_assoc]

/-- Differentiate in the original model variable to avoid dividing by the cap mass.
This works unchanged when the continuous part has mass zero. -/
private theorem hasDerivAt_inverseBracket (n : ℕ) (u d D x : ℝ)
    (hD : D ≠ 0) (hx : d + D * x ≠ 0) :
    HasDerivAt (fun a => inverseBracket n (1 + d * u / D) (u * a)
      (Real.log (d + D * a) - Real.log d)) (D / (d + D * x) * (1 - u * x) ^ n) x := by
  induction n with
  | zero =>
    have hl := ((((hasDerivAt_id' x).const_mul D).const_add d).log hx).sub_const (Real.log d)
    simpa [inverseBracket] using hl
  | succ n ih =>
    have ht : HasDerivAt (fun a => (1 - (1 - u * a) ^ (n + 1)) / ((n : ℝ) + 1))
        (u * (1 - u * x) ^ n) x := by
      convert (((((hasDerivAt_id' x).const_mul u).const_sub 1).fun_pow (n + 1)).const_sub
        1).div_const ((n : ℝ) + 1) using 1
      simp only [Nat.cast_succ, Nat.add_sub_cancel, mul_one]
      field_simp
    simp only [inverseBracket_succ]
    convert (ih.const_mul (1 + d * u / D)).fun_sub ht using 1
    rw [pow_succ]
    field_simp
    ring

variable {c d D : ℝ}

private theorem integral_inverseBracket (h n : ℕ) (hc : c ∈ Icc 0 1)
    (hd : 0 < d) (hD : 0 < D) :
    (∫ a in (0 : ℝ)..(1 / P h c), D / (d + D * a) * (1 - m h c * a) ^ n) =
      inverseBracket n (1 + d * m h c / D) c (Real.log (1 + D / (d * P h c))) := by
  have hp := P_pos h hc
  have hden : ∀ a ∈ uIcc (0 : ℝ) (1 / P h c), d + D * a ≠ 0 := by
    rw [uIcc_of_le (by positivity : 0 ≤ 1 / P h c)]
    exact fun a ha => (add_pos_of_pos_of_nonneg hd (mul_nonneg hD.le ha.1)).ne'
  have hi : ContinuousOn (fun a => D / (d + D * a) * (1 - m h c * a) ^ n)
      (uIcc (0 : ℝ) (1 / P h c)) :=
    (continuousOn_const.div (by fun_prop) hden).mul (by fun_prop)
  have hl : Real.log (d + D * (1 / P h c)) - Real.log d =
      Real.log (1 + D / (d * P h c)) := by
    rw [← Real.log_div (by positivity) hd.ne']
    congr 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun a ha => hasDerivAt_inverseBracket n (m h c) d D a hD.ne' (hden a ha))
    hi.intervalIntegrable, m_mul_cut h hc, hl]
  simp [inverseBracket]

/-- Equation (inverse). The atom is the second summand, also at c = 0.
The identity in fact holds for every natural h. -/
theorem F_neg_one_sub_one_eq_inverseRHS (h : ℕ) (hc : c ∈ Icc 0 1)
    (hd : 0 < d) (hD : 0 < D) :
    F h c d D (-1) - 1 =
      inverseRHS h (P h c) c d D (Real.log (1 + D / (d * P h c))) := by
  have hp := P_pos h hc
  have hatom : (1 - c) ^ h * (d + D * (1 / P h c))⁻¹ =
      (1 - c) ^ h * P h c / (D + d * P h c) := by
    field_simp
    ring
  simp only [F, expect, zpow_neg_one, hatom, inverseRHS]
  rw [show c * P h c = m h c from rfl, ← integral_inverseBracket h (h - 1) hc hd hD,
    ← intervalIntegral.integral_const_mul]
  congr 2
  apply intervalIntegral.integral_congr
  intro a _
  dsimp only
  field_simp

/-- Equation (atanh). From index 12 on, the odd denominators are at least 25. -/
theorem log_one_add_le_atanh12 {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ atanh12 (x / (x + 2)) := by
  set r := x / (x + 2)
  have hr : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one (by positivity : 0 < x + 2)).mpr (by linarith)
  have hs : HasSum (fun i : ℕ => 2 * (r ^ (2 * i + 1) / (2 * (i : ℝ) + 1)))
      (Real.log (1 + x)) := by
    convert Real.hasSum_log_one_add hx using 1
    ext i
    dsimp [r]
    ring
  have ht := (hasSum_nat_add_iff' 12).mpr hs
  rw [← Finset.mul_sum] at ht
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg r)
    (pow_lt_one₀ hr hr1 (by decide : (2 : ℕ) ≠ 0))).mul_left (2 * r ^ 25 / 25)
  unfold atanh12
  rw [← sub_le_iff_le_add', div_mul_eq_div_div, div_eq_mul_inv _ (1 - r ^ 2)]
  refine hasSum_le (fun i => ?_) ht hg
  calc
    _ ≤ 2 * (r ^ (2 * (i + 12) + 1) / 25) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      push_cast
      linarith
    _ = _ := by
      rw [show 2 * (i + 12) + 1 = 25 + 2 * i by omega, pow_add, pow_mul]
      ring

/-- The form used for the reciprocal moment, with r = D / (D + 2 d p). -/
theorem log_inverse_le_atanh12 {p : ℝ} (hp : 0 < p) (hd : 0 < d) (hD : 0 < D) :
    Real.log (1 + D / (d * p)) ≤ atanh12 (D / (D + 2 * d * p)) := by
  have he : D / (d * p) / (D / (d * p) + 2) = D / (D + 2 * d * p) := by
    field_simp
  rw [← he]
  exact log_one_add_le_atanh12 (by positivity)

/-- The numerical reciprocal bound, including c = 0. -/
theorem F_neg_one_sub_one_le_W12 (h : ℕ) (hc : c ∈ Icc 0 1)
    (hd : 0 < d) (hD : 0 < D) :
    F h c d D (-1) - 1 ≤ W12 h c d D := by
  have hp := P_pos h hc
  have hc0 := hc.1
  rw [F_neg_one_sub_one_eq_inverseRHS h hc hd hD]
  unfold W12 W12OfP inverseRHS inverseBracket
  gcongr
  exact log_inverse_le_atanh12 hp hd hD

/-- At the degenerate endpoint the atom alone gives the whole expression. -/
@[simp] theorem W12_zero (h : ℕ) (d D : ℝ) : W12 h 0 d D = 1 / (d + D) - 1 := by
  simp [W12, W12OfP, inverseRHS, add_comm]

theorem F_neg_one_sub_one_zero (h : ℕ) (d D : ℝ) :
    F h 0 d D (-1) - 1 = W12 h 0 d D := by
  simp [F, expect, m, one_div]

/-- A rational evaluation of W₁₂ with the value of P h c supplied as p. -/
def W12Rat (h : ℕ) (p c d D : ℚ) : ℚ := W12OfP h p c d D

theorem cast_W12Rat (h : ℕ) (p c d D : ℚ) :
    (W12Rat h p c d D : ℝ) = W12OfP h (p : ℝ) c d D := by
  unfold W12Rat W12OfP inverseRHS inverseBracket atanh12
  push_cast
  rfl

theorem cast_W12Rat_eq_W12 (h : ℕ) {p c : ℚ} (d D : ℚ) (hp : (p : ℝ) = P h c) :
    (W12Rat h p c d D : ℝ) = W12 h c d D := by
  rw [cast_W12Rat, hp, W12]

theorem F_neg_one_sub_one_le_W12Rat (h : ℕ) {p c d D : ℚ}
    (hp : (p : ℝ) = P h c) (hc : c ∈ Icc 0 1) (hd : 0 < d) (hD : 0 < D) :
    F h c d D (-1) - 1 ≤ (W12Rat h p c d D : ℝ) := by
  rw [cast_W12Rat_eq_W12 h d D hp]
  apply F_neg_one_sub_one_le_W12
  · exact ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2⟩
  · exact_mod_cast hd
  · exact_mod_cast hD

/-- Exact rational input p for W12Rat, even when the cap parameter vanishes. -/
def inversePRat (h : ℕ) (c : ℚ) : ℚ :=
  if c = 0 then 1 else ((1 - (1 - c) ^ (h + 1)) / ((h : ℚ) + 1)) / c

theorem cast_inversePRat (h : ℕ) (c : ℚ) :
    (inversePRat h c : ℝ) = P h c := by
  by_cases hc : c = 0
  · simp [hc, inversePRat]
  rw [inversePRat, ite_eq_right hc]
  push_cast
  rw [← m_eq, m, mul_div_cancel_left₀ _ (by exact_mod_cast hc : (c : ℝ) ≠ 0)]

end Cap
end Segments
