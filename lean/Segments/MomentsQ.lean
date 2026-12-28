-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.CapLaw
public import Segments.InverseModel

@[expose] public section
noncomputable section
namespace Segments
namespace Cap

-- Exact rational cap moments in Sections 3 and 6.
set_option autoImplicit false
open Set MeasureTheory

/-- The normalization shared with the reciprocal moment. -/
abbrev Pq (h : ℕ) (c : ℚ) : ℚ := inversePRat h c

theorem cast_Pq (h : ℕ) (c : ℚ) : (Pq h c : ℝ) = P h c :=
  cast_inversePRat h c

def mq (h : ℕ) (c : ℚ) : ℚ := c * Pq h c

theorem cast_mq (h : ℕ) (c : ℚ) : (mq h c : ℝ) = m h c := by
  rw [mq, Rat.cast_mul, cast_Pq, m]

variable {c : ℝ}

private theorem F_layer_succ (h : ℕ) (hc : c ∈ Icc 0 1) (d D : ℝ) (k : ℕ) :
    F h c d D (↑(k + 1 : ℕ)) = d ^ (k + 1) +
      ((k : ℝ) + 1) * D * ∫ a in (0 : ℝ)..(1 / P h c),
        (d + D * a) ^ k * (1 - m h c * a) ^ h := by
  have hd : ∀ a ∈ Icc 0 (1 / P h c), HasDerivAt (fun x => (d + D * x) ^ (k + 1))
      (((k : ℝ) + 1) * D * (d + D * a) ^ k) a := by
    intro a _
    convert (((hasDerivAt_id' a).const_mul D).const_add d).pow (k+1) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  unfold F
  simp only [zpow_natCast]
  rw [expect_layer h hc le_rfl hd
    ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self),
    integral_survival h hc le_rfl, mul_zero, add_zero]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]

/-- Multiplying the density by the affine factor 1 - m a gives h m times
the survival, with the additional factor 1 - c at the endpoint atom. -/
private theorem F_density (h : ℕ) (hc : c ∈ Icc 0 1) (d D : ℝ) (k : ℕ) :
    (D + d * m h c) * F h c d D k - m h c * F h c d D (↑(k + 1 : ℕ)) =
      (h : ℝ) * m h c * D * (∫ a in (0 : ℝ)..(1 / P h c),
        (d + D * a) ^ k * (1 - m h c * a) ^ h) +
        D * (1 - c) ^ (h + 1) * (d + D * (1 / P h c)) ^ k := by
  unfold F expect
  simp only [zpow_natCast]
  rw [mul_add, mul_add (m h c), add_sub_add_comm]
  congr 1
  · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    apply intervalIntegral.integral_congr
    intro a _
    cases h with
    | zero => simp
    | succ h =>
      simp only [Nat.succ_sub_one, pow_succ]
      ring
  · rw [pow_succ (1 - c), pow_succ (d + D * (1 / P h c))]
    linear_combination -D * (1-c)^h * (d + D * (1 / P h c))^k * m_mul_cut h hc

/-- A recurrence in the order k, with the integral eliminated. No division
by D is needed, and h may vanish. -/
theorem F_mul_succ (h : ℕ) (hc : c ∈ Icc 0 1) (d D : ℝ) (k : ℕ) :
    m h c * ((h : ℝ) + 1 + k) * F h c d D (↑(k + 1 : ℕ)) =
      ((k : ℝ) + 1) * ((D + d * m h c) * F h c d D k -
        D * (1 - c) ^ (h + 1) * (d + D * (1 / P h c)) ^ k) +
      h * m h c * d ^ (k + 1) := by
  linear_combination (h : ℝ) * m h c * F_layer_succ h hc d D k -
    ((k : ℝ) + 1) * F_density h hc d D k

namespace MomentsQ

/-- Integer numerator over q^k times (h+1)(h+2)...(h+k), where q is the
common scale of the coefficients. Only the final fraction needs reduction. -/
def num (h : ℕ) (A B R E : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 =>
    let fac : ℤ := (h + 1).ascFactorial k
    ((k : ℤ) + 1) * (A * num h A B R E k - B * R ^ k * fac) +
      (h : ℤ) * E ^ (k + 1) * fac

/-- At a nonzero cap parameter, s is the rational m. Clear its denominator
and those of c, d and D together. -/
def eval (h : ℕ) (s c d D : ℚ) (k : ℕ) : ℚ :=
  let q := s.num * c.den * d.den * D.den
  let E := d.num * s.num * c.den * D.den
  let u := D.num * s.den * d.den
  let A := u * c.den + E
  let B := D.num * (s.den - ((h : ℤ) + 1) * s.num) * d.den * c.den
  let R := E + u * c.num
  Rat.divInt (num h A B R E k) (q ^ k * (h + 1).ascFactorial k)

private theorem num_eq (h : ℕ) (hc : c ∈ Icc 0 1) (d D w : ℝ) (q A B R E : ℤ)
    (hq : (q : ℝ) = w * m h c)
    (hA : (A : ℝ) = w * (D + d * m h c))
    (hB : (B : ℝ) = w * (D * (1 - c) ^ (h + 1)))
    (hR : (R : ℝ) = q * (d + D * (1 / P h c)))
    (hE : (E : ℝ) = q * d) (k : ℕ) :
    (num h A B R E k : ℝ) = (q : ℝ) ^ k * (h + 1).ascFactorial k * F h c d D k := by
  induction k with
  | zero =>
    simp only [num, Int.cast_one, pow_zero, Nat.ascFactorial_zero, Nat.cast_one, one_mul,
      Nat.cast_zero, F, zpow_zero]
    exact (expect_const h hc 1).symm
  | succ k ih =>
    rw [num]
    dsimp only
    push_cast
    rw [ih, hA, hB, hR, hE, hq, Nat.ascFactorial_succ]
    push_cast
    rw [mul_pow (w * m h c) (d + D * (1 / P h c))]
    have recF := F_mul_succ h hc d D k
    push_cast at recF
    linear_combination -w * (w * m h c) ^ k * ((h + 1).ascFactorial k : ℝ) *
      recF

private theorem num_cast (x : ℚ) : (x.num : ℝ) = x * x.den := by
  exact (div_eq_iff (by exact_mod_cast x.den_ne_zero : (x.den : ℝ) ≠ 0)).mp
    (Rat.cast_def x).symm

private theorem cast_eval (h : ℕ) (s c d D : ℚ) (hc : (c : ℝ) ∈ Icc 0 1)
    (hs : (s : ℝ) = m h c) (hs0 : (s : ℝ) ≠ 0) (k : ℕ) :
    (eval h s c d D k : ℝ) = F h c d D k := by
  let w : ℝ := (s.den : ℝ) * c.den * d.den * D.den
  have hw : w ≠ 0 := by
    dsimp [w]
    exact_mod_cast mul_ne_zero (mul_ne_zero (mul_ne_zero s.den_ne_zero c.den_ne_zero)
      d.den_ne_zero) D.den_ne_zero
  have hq : ((s.num * c.den * d.den * D.den : ℤ) : ℝ) = w * m h c := by
    push_cast
    rw [num_cast, hs]
    dsimp [w]
    ring
  unfold eval
  dsimp only
  rw [Rat.cast_divInt, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have hq0 := mul_ne_zero hw (hs ▸ hs0 : m h c ≠ 0)
  have hf : ((h + 1).ascFactorial k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ascFactorial_pos h k).ne'
  refine (div_eq_iff (mul_ne_zero (pow_ne_zero k (hq.trans_ne hq0)) hf)).mpr ?_
  rw [mul_comm (F _ _ _ _ _)]
  refine num_eq h hc d D w _ _ _ _ _ hq ?_ ?_ ?_ ?_ k
  · push_cast
    simp only [num_cast, hs, w]
    ring
  · have hT : (1 - (c : ℝ)) ^ (h + 1) = 1 - ((h : ℝ) + 1) * m h c := by
      have hm := (eq_div_iff (by positivity : (h : ℝ) + 1 ≠ 0)).mp (m_eq h c)
      linarith
    push_cast
    simp only [num_cast, hs, hT, w]
    ring
  · push_cast
    simp only [num_cast, hs]
    linear_combination -(s.den : ℝ) * c.den * d.den * D.den * D * m_mul_cut h hc
  · push_cast
    simp only [num_cast, hs]
    ring

end MomentsQ

/-- Exact affine moments. At c = 0 the law is a single atom at 1. -/
def Fq (h : ℕ) (c d D : ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => if c = 0 then (d + D) ^ (k + 1)
      else MomentsQ.eval h (mq h c) c d D (k + 1)

theorem cast_Fq (h : ℕ) {c : ℚ} (d D : ℚ) (k : ℕ) (hc : c ∈ Icc 0 1) :
    (Fq h c d D k : ℝ) = F h c d D k := by
  have hc' : (c : ℝ) ∈ Icc 0 1 := ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2⟩
  cases k with
  | zero =>
    simp only [Fq, Rat.cast_one, F, Nat.cast_zero, zpow_zero]
    exact (expect_const h hc' 1).symm
  | succ k =>
    rw [Fq]
    by_cases h0 : c = 0
    · subst c
      simp only [F, zpow_natCast]
      simp [expect, m]
    rw [ite_eq_right h0]
    apply MomentsQ.cast_eval h _ c d D hc' (cast_mq h c)
    rw [cast_mq, m]
    exact mul_ne_zero (by exact_mod_cast h0) (P_pos h hc').ne'

/-- The model has mean 1, so its variance is its second moment minus 1. -/
def vq (h : ℕ) (c : ℚ) : ℚ := Fq h c 0 1 2 - 1

theorem cast_vq (h : ℕ) {c : ℚ} (hc : c ∈ Icc 0 1) : (vq h c : ℝ) = v h c := by
  have hc' : (c : ℝ) ∈ Icc 0 1 := ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2⟩
  rw [vq, Rat.cast_sub, cast_Fq h _ _ _ hc, F]
  simp only [Rat.cast_zero, Rat.cast_one, one_mul, zero_add, zpow_natCast,
    expect_sq h hc', add_sub_cancel_left]

end Cap
end Segments
