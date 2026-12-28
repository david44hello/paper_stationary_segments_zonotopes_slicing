-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PolynomialDefs
public import Segments.Polar

@[expose] public section
noncomputable section

namespace Segments
namespace TentPoly

set_option autoImplicit false

open Set MeasureTheory

/-! On the unit slice it suffices to identify these primitives with the
mixed moments. The primitive for a cubic also handles lower degrees. -/

theorem intTerm (i : ℕ) (p a b : ℝ) :
    (∫ x in a..b, p * ((i : ℝ) + 1) * x^i) = p * (b^(i+1) - a^(i+1)) := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  field_simp

theorem diff_prim3 (i : ℕ) (p q r t a b : ℝ) :
    diff (prim3 i p q r t 1) a b =
      ∫ x in a..b, x^i * (p * ((i : ℝ)+1) + q * ((i : ℝ)+2)*x +
        r * ((i : ℝ)+3)*x^2 + t * ((i : ℝ)+4)*x^3) := by
  have h (x : ℝ) : x^i * (p * ((i : ℝ)+1) + q * ((i : ℝ)+2)*x +
      r * ((i : ℝ)+3)*x^2 + t * ((i : ℝ)+4)*x^3) =
      p * ((i : ℝ)+1)*x^i +
      q * (((i+1 : ℕ) : ℝ)+1)*x^(i+1) +
      r * (((i+2 : ℕ) : ℝ)+1)*x^(i+2) +
      t * (((i+3 : ℕ) : ℝ)+1)*x^(i+3) := by
    push_cast
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intTerm, intTerm, intTerm, intTerm]
  · unfold diff prim3
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem piece3 {i : ℕ} {p q r t a b w : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, w * (x^i * (p * ((i : ℝ)+1) + q * ((i : ℝ)+2)*x +
      r * ((i : ℝ)+3)*x^2 + t * ((i : ℝ)+4)*x^3)) = f x) :
    w * diff (prim3 i p q r t 1) a b = ∫ x in a..b, f x := by
  rw [diff_prim3, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rwa [uIcc_of_le hab]

theorem piece2 {i : ℕ} {p q r a b w : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, w * (x^i * (p * ((i : ℝ)+1) + q * ((i : ℝ)+2)*x +
      r * ((i : ℝ)+3)*x^2)) = f x) :
    w * diff (prim2 i p q r 1) a b = ∫ x in a..b, f x := by
  have he : prim2 i p q r (1 : ℝ) = prim3 i p q r 0 1 := by
    funext x
    simp [prim2, prim3]
  rw [he]
  apply piece3 hab
  simpa only [zero_mul, add_zero] using hf

theorem piece1 {i : ℕ} {p q a b w : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, w * (x^i * (p * ((i : ℝ)+1) + q * ((i : ℝ)+2)*x)) = f x) :
    w * diff (prim1 i p q 1) a b = ∫ x in a..b, f x := by
  have he : prim1 i p q (1 : ℝ) = prim2 i p q 0 1 := by
    funext x
    simp [prim1, prim2]
  rw [he]
  apply piece2 hab
  simpa only [zero_mul, add_zero] using hf

def T (a x : ℝ) : ℝ := (1-a^2) * tent a x

theorem T_cont (a : ℝ) : Continuous (T a) :=
  continuous_const.mul (Polar.continuous_tent_graph a)

theorem T_left {a x : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hx : x ≤ a) :
    T a x = (1-a)*(1+x) := by
  rw [T, Polar.tent_left ha.1 ha.2.le hx]
  have hp : 0 < 1+a := by linarith [ha.1]
  field_simp
  ring

theorem T_right {a x : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hx : a ≤ x) :
    T a x = (1+a)*(1-x) := by
  rw [T, Polar.tent_right ha.1.le ha.2 hx]
  have hp : 0 < 1-a := by linarith [ha.2]
  field_simp
  ring

theorem split_int {f : ℝ → ℝ} (hf : Continuous f) (a b c : ℝ) :
    (∫ x in a..c, f x) = (∫ x in a..b, f x) + ∫ x in b..c, f x :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable a b) (hf.intervalIntegrable b c)).symm

theorem U1_eq {i : ℕ} {p q a : ℝ} (hp : p * ((i : ℝ)+1) = 360)
    (hq : q * ((i : ℝ)+2) = 360) (ha : a ∈ Ioo (-1 : ℝ) 1) :
    U1 i p q 1 a = 360 * polarM1 i (T a) := by
  have hc : Continuous (fun x => 360 * (x^i * T a x)) :=
    continuous_const.mul ((continuous_id.pow i).mul (T_cont a))
  rw [U1, polarM1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by norm_num : (-1 : ℝ) ≤ 1), ← intervalIntegral.integral_const_mul, split_int hc (-1) a 1]
  refine congrArg₂ (· + ·) (piece1 ha.1.le ?_) (piece1 ha.2.le ?_)
  · intro x hx
    rw [hp, hq, T_left ha hx.2]
    ring
  · intro x hx
    rw [hp, neg_mul, hq, T_right ha hx.1]
    ring

theorem U2_eq {i : ℕ} {p q r a b : ℝ} (hp : p * ((i : ℝ)+1) = 180)
    (hq : q * ((i : ℝ)+2) = 180) (hr : r * ((i : ℝ)+3) = 180)
    (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1) (hab : a ≤ b) :
    U2 i p q r 1 a b = 360 * polarM2 i (T a) (T b) := by
  have hc : Continuous (fun x => 180 * (x^i * T a x * T b x)) :=
    continuous_const.mul (((continuous_id.pow i).mul (T_cont a)).mul (T_cont b))
  have h2 (z : ℝ) : 360 * (z / 2) = 180 * z := by ring
  rw [U2, polarM2, h2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by norm_num : (-1 : ℝ) ≤ 1), ← intervalIntegral.integral_const_mul,
    split_int hc (-1) b 1, split_int hc (-1) a b]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (piece2 ha.1.le ?_) (piece2 hab ?_))
    (piece2 hb.2.le ?_)
  · intro x hx
    rw [hp, mul_assoc 2 q, hq, hr, T_left ha hx.2, T_left hb (hx.2.trans hab)]
    ring
  · intro x hx
    rw [hp, zero_mul, neg_mul, hr, T_right ha hx.1, T_left hb hx.2]
    ring
  · intro x hx
    rw [hp, neg_mul, mul_assoc 2 q, hq, hr, T_right ha (hab.trans hx.1), T_right hb hx.1]
    ring

theorem U3_eq {i : ℕ} {p q r t a b c : ℝ} (hp : p * ((i : ℝ)+1) = 120)
    (hq : q * ((i : ℝ)+2) = 120) (hr : r * ((i : ℝ)+3) = 120)
    (ht : t * ((i : ℝ)+4) = 120) (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1)
    (hc : c ∈ Ioo (-1 : ℝ) 1) (hab : a ≤ b) (hbc : b ≤ c) :
    U3 i p q r t 1 a b c = 360 * polarM3 i (T a) (T b) (T c) := by
  have hf : Continuous (fun x => 120 * (x^i * T a x * T b x * T c x)) :=
    continuous_const.mul ((((continuous_id.pow i).mul (T_cont a)).mul (T_cont b)).mul (T_cont c))
  have h3 (z : ℝ) : 360 * (z / 3) = 120 * z := by ring
  rw [U3, polarM3, h3, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by norm_num : (-1 : ℝ) ≤ 1), ← intervalIntegral.integral_const_mul,
    split_int hf (-1) c 1, split_int hf (-1) b c, split_int hf (-1) a b]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (piece3 ha.1.le ?_) (piece3 hab ?_)) (piece3 hbc ?_))
    (piece3 hc.2.le ?_)
  · intro x hx
    rw [hp, mul_assoc 3 q, hq, mul_assoc 3 r, hr, ht, T_left ha hx.2,
      T_left hb (hx.2.trans hab), T_left hc (hx.2.trans (hab.trans hbc))]
    ring
  · intro x hx
    rw [hp, hq, neg_mul r, hr, neg_mul t, ht, T_right ha hx.1,
      T_left hb hx.2, T_left hc (hx.2.trans hbc)]
    ring
  · intro x hx
    rw [hp, neg_mul q, hq, neg_mul r, hr, ht, T_right ha (hab.trans hx.1),
      T_right hb hx.1, T_left hc hx.2]
    ring
  · intro x hx
    rw [hp, neg_mul (3*q), mul_assoc 3 q, hq, mul_assoc 3 r, hr, neg_mul t, ht,
      T_right ha ((hab.trans hbc).trans hx.1), T_right hb (hbc.trans hx.1), T_right hc hx.1]
    ring

end TentPoly
end Segments
