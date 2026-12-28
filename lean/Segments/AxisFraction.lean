-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.AxisCalc

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false
namespace Axis

namespace Calc

/-! Evaluation of each fraction operation in ℝ. -/
def val (a : F) := ((a.p:ℝ)-a.m)/a.d

variable (a b : F)

theorem den_ne : (a.d:ℝ) ≠ 0 := by exact_mod_cast a.hd

@[simp] theorem val_ofN (n : ℕ) : val (ofN n) = (n:ℝ) := by simp [val, ofN]
@[simp] theorem val_zero : val 0 = 0 := (val_ofN 0).trans Nat.cast_zero
@[simp] theorem val_one : val 1 = 1 := (val_ofN 1).trans Nat.cast_one
@[simp] theorem val_num (n : ℕ) [n.AtLeastTwo] : val (no_index (OfNat.ofNat n)) = (OfNat.ofNat n : ℝ) :=
  (val_ofN n).trans Nat.cast_ofNat

@[simp] theorem val_add : val (a+b) = val a + val b := by
  change (((a.p*b.d+b.p*a.d : ℕ):ℝ)-((a.m*b.d+b.m*a.d : ℕ):ℝ))/((a.d*b.d:ℕ):ℝ) = _
  unfold val
  push_cast
  have ha := den_ne a
  have hb := den_ne b
  field_simp
  ring

@[simp] theorem val_sub : val (a-b) = val a - val b := by
  change (((a.p*b.d+b.m*a.d : ℕ):ℝ)-((a.m*b.d+b.p*a.d : ℕ):ℝ))/((a.d*b.d:ℕ):ℝ) = _
  unfold val
  push_cast
  have ha := den_ne a
  have hb := den_ne b
  field_simp
  ring

@[simp] theorem val_mul : val (a*b) = val a * val b := by
  change (((a.p*b.p+a.m*b.m : ℕ):ℝ)-((a.m*b.p+a.p*b.m : ℕ):ℝ))/((a.d*b.d:ℕ):ℝ) = _
  unfold val
  push_cast
  rw [div_mul_div_comm]
  ring

@[simp] theorem val_pow (n : ℕ) : val (a^n) = val a ^ n := by
  change val (power a n) = _
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power,val_mul,ih,pow_succ]

@[simp] theorem val_div : val (a/b) = val a / val b := by
  change val (divide a b) = _
  unfold divide
  split
  next h =>
    unfold val
    simp only [Nat.cast_mul,Nat.cast_sub h.le]
    rw [div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
    ring
  next h =>
    split
    next h' =>
      unfold val
      simp only [Nat.cast_mul,Nat.cast_sub h'.le]
      rw [show (b.m:ℝ)-b.p = -((b.p:ℝ)-b.m) by ring, mul_neg, div_neg, div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
      ring
    next h' =>
      have he : b.p = b.m := by omega
      have hb : val b = 0 := by simp [val,he]
      simp [hb]

theorem le_iff_val : a ≤ b ↔ val a ≤ val b := by
  have ha := lt_of_le_of_ne (Nat.cast_nonneg a.d : (0:ℝ) ≤ _) (den_ne a).symm
  have hb := lt_of_le_of_ne (Nat.cast_nonneg b.d : (0:ℝ) ≤ _) (den_ne b).symm
  change a.p*b.d+b.m*a.d ≤ a.m*b.d+b.p*a.d ↔ _
  rw [val,val,div_le_div_iff₀ ha hb]
  have h : (a.p:ℝ)*b.d+b.m*a.d ≤ (a.m:ℝ)*b.d+b.p*a.d ↔
      ((a.p:ℝ)-a.m)*b.d ≤ ((b.p:ℝ)-b.m)*a.d := by constructor <;> intro h <;> linarith
  rw [← h]
  norm_cast

@[simp] theorem val_min : val (min a b) = min (val a) (val b) := by
  change val (if a ≤ b then a else b) = _
  simp only [le_iff_val,apply_ite val,min_def]

@[simp] theorem val_max : val (max a b) = max (val a) (val b) := by
  change val (if a ≤ b then b else a) = _
  simp only [le_iff_val,apply_ite val,max_def]

@[simp] theorem roundDown_eq : roundDown a = ⌊val a⌋₊ := by
  rw [roundDown,val,Nat.floor_div_natCast,← Int.floor_toNat,
    show (a.p:ℝ) - a.m = (((a.p:ℤ)-a.m:ℤ):ℝ) by push_cast; rfl,Int.floor_intCast]
  simp

@[simp] theorem roundUp_eq : roundUp a = ⌈val a⌉ := by
  rw [roundUp,val,← neg_inj,neg_neg,← Int.floor_neg,← neg_div,neg_sub,Int.floor_div_natCast,
    show (a.m:ℝ)-a.p = (((a.m:ℤ)-a.p:ℤ):ℝ) by push_cast; rfl,Int.floor_intCast]

@[simp] theorem approx_eq (n : ℕ) : approx n = Nat.sqrt n := by
  unfold approx
  dsimp only
  split
  · exact Nat.eq_sqrt'.mpr ‹_›
  rfl

end Calc
end Axis
end Segments
