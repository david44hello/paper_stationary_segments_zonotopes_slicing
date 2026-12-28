-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false

-- Exact arithmetic for Section 6 terminal tests.
namespace Fast

/-- Signed numerator p - n, with neither cancellation nor coprimality required.
All three numerical fields reduce using the kernel's natural number operations. -/
structure Q where
  p : ℕ
  n : ℕ
  d : ℕ
  pos : 0 < d

namespace Q

def val (x : Q) : ℚ := ((x.p : ℚ) - x.n) / x.d

def ofRat (x : ℚ) : Q := ⟨x.num.toNat, (-x.num).toNat, x.den, x.den_pos⟩
def nat (m : ℕ) : Q := ⟨m, 0, 1, Nat.one_pos⟩

instance (m : ℕ) : OfNat Q m := ⟨nat m⟩

-- Keep Nat.add and Nat.mul explicit. Avoiding instance projections in these
-- expressions makes a substantial difference during kernel reduction.
instance : Add Q := ⟨fun x y =>
  ⟨Nat.add (Nat.mul x.p y.d) (Nat.mul y.p x.d), Nat.add (Nat.mul x.n y.d) (Nat.mul y.n x.d), Nat.mul x.d y.d, Nat.mul_pos x.pos y.pos⟩⟩

instance : Sub Q := ⟨fun x y =>
  ⟨Nat.add (Nat.mul x.p y.d) (Nat.mul y.n x.d), Nat.add (Nat.mul x.n y.d) (Nat.mul y.p x.d), Nat.mul x.d y.d, Nat.mul_pos x.pos y.pos⟩⟩

instance : Neg Q := ⟨fun x => ⟨x.n, x.p, x.d, x.pos⟩⟩

instance : Mul Q := ⟨fun x y =>
  ⟨Nat.add (Nat.mul x.p y.p) (Nat.mul x.n y.n), Nat.add (Nat.mul x.p y.n) (Nat.mul x.n y.p), Nat.mul x.d y.d, Nat.mul_pos x.pos y.pos⟩⟩

/-- Only the divisor needs sign normalization. A zero divisor gives zero,
including when its two numerator fields coincide at a nonzero value. -/
def divide (x y : Q) : Q :=
  if h : y.n < y.p then
    ⟨Nat.mul x.p y.d, Nat.mul x.n y.d, Nat.mul x.d (Nat.sub y.p y.n),
      Nat.mul_pos x.pos (Nat.sub_pos_of_lt h)⟩
  else if h : y.p < y.n then
    ⟨Nat.mul x.n y.d, Nat.mul x.p y.d, Nat.mul x.d (Nat.sub y.n y.p),
      Nat.mul_pos x.pos (Nat.sub_pos_of_lt h)⟩
  else 0

instance : Div Q := ⟨divide⟩

def power (x : Q) (k : ℕ) : Q :=
  if x.n ≤ x.p then ⟨Nat.pow (Nat.sub x.p x.n) k, 0, Nat.pow x.d k, Nat.pow_pos x.pos⟩
  else if k % 2 = 0 then ⟨Nat.pow (Nat.sub x.n x.p) k, 0, Nat.pow x.d k, Nat.pow_pos x.pos⟩
  else ⟨0, Nat.pow (Nat.sub x.n x.p) k, Nat.pow x.d k, Nat.pow_pos x.pos⟩

instance : Pow Q ℕ := ⟨power⟩

def lt (x y : Q) : Bool :=
  Nat.blt (Nat.add (Nat.mul x.p y.d) (Nat.mul y.n x.d))
    (Nat.add (Nat.mul y.p x.d) (Nat.mul x.n y.d))
def le (x y : Q) : Bool :=
  Nat.ble (Nat.add (Nat.mul x.p y.d) (Nat.mul y.n x.d))
    (Nat.add (Nat.mul y.p x.d) (Nat.mul x.n y.d))

instance : Max Q := ⟨fun x y => bif x.le y then y else x⟩
instance : Min Q := ⟨fun x y => bif x.le y then x else y⟩

variable (x y : Q)

@[simp] theorem val_ofRat (r : ℚ) : (ofRat r).val = r := by
  have he : (r.num.toNat : ℤ) - (-r.num).toNat = r.num := by omega
  have he' : (r.num.toNat : ℚ) - (-r.num).toNat = r.num := by exact_mod_cast he
  simp only [val, ofRat, he', Rat.num_div_den]

@[simp] theorem val_nat (k : ℕ) : (nat k).val = k := by simp [val, nat]

@[simp] theorem val_lit (k : ℕ) : (ofNat(k) : Q).val = (k : ℚ) := val_nat k

@[simp] theorem val_add : (x+y).val = x.val + y.val := by
  change (((↑(x.p * y.d + y.p * x.d) : ℚ) - ↑(x.n * y.d + y.n * x.d)) /
    ↑(x.d * y.d)) = _ + _
  have hx := x.pos
  have hy := y.pos
  unfold val
  push_cast
  field_simp
  ring

@[simp] theorem val_sub : (x-y).val = x.val - y.val := by
  change (((↑(x.p * y.d + y.n * x.d) : ℚ) - ↑(x.n * y.d + y.p * x.d)) /
    ↑(x.d * y.d)) = _ - _
  have hx := x.pos
  have hy := y.pos
  unfold val
  push_cast
  field_simp
  ring

@[simp] theorem val_neg : (-x).val = -x.val := by
  change ((x.n : ℚ) - x.p) / x.d = _
  unfold val
  rw [← neg_sub, neg_div]

@[simp] theorem val_mul : (x*y).val = x.val * y.val := by
  change (((↑(x.p * y.p + x.n * y.n) : ℚ) - ↑(x.p * y.n + x.n * y.p)) /
    ↑(x.d * y.d)) = _ * _
  unfold val
  rw [div_mul_div_comm]
  push_cast
  ring

@[simp] theorem val_div : (x/y).val = x.val / y.val := by
  change (divide x y).val = _
  unfold divide
  have hd := y.pos
  split_ifs with h g
  · have hp : (0 : ℚ) < y.p - (y.n : ℚ) := sub_pos.mpr (by exact_mod_cast h)
    have hx := x.pos
    simp only [val, Nat.mul_eq, Nat.sub_eq, Nat.cast_mul, Nat.cast_sub h.le]
    field_simp
  · have hp : (0 : ℚ) < y.n - (y.p : ℚ) := sub_pos.mpr (by exact_mod_cast g)
    have hx := x.pos
    simp only [val, Nat.mul_eq, Nat.sub_eq, Nat.cast_mul, Nat.cast_sub g.le]
    rw [← neg_sub (y.n : ℚ) (y.p : ℚ)]
    field_simp
    ring
  · have he : y.p = y.n := by omega
    rw [val_lit]
    simp [val, he]

@[simp] theorem val_pow (k : ℕ) : (x^k).val = x.val^k := by
  change (power x k).val = _
  unfold power
  split
  next h => simp [val, Nat.cast_sub h, div_pow]
  next h =>
    have he : (x.p : ℚ) - x.n = -((x.n : ℚ) - x.p) := by ring
    have hn := le_of_not_ge h
    split
    next hk =>
      have heven : Even k := Nat.even_iff.mpr hk
      simp only [val, Nat.cast_zero, sub_zero, Nat.pow_eq, Nat.sub_eq, Nat.cast_pow,
        Nat.cast_sub hn, div_pow, he, heven.neg_pow]
    next hk =>
      have hodd : Odd k := Nat.odd_iff.mpr (by omega)
      simp only [val, Nat.cast_zero, zero_sub, Nat.pow_eq, Nat.sub_eq, Nat.cast_pow,
        Nat.cast_sub hn, div_pow, he, hodd.neg_pow]

@[simp] theorem lt_iff : x.lt y = true ↔ x.val < y.val := by
  have hx := x.pos
  have hy := y.pos
  unfold lt val
  change (Nat.blt (x.p*y.d + y.n*x.d) (y.p*x.d + x.n*y.d) = true) ↔ _
  rw [Nat.blt_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    have h' : (x.p:ℚ)*y.d + y.n*x.d < y.p*x.d + x.n*y.d := by exact_mod_cast h
    linarith
  · intro h
    have h' : (x.p:ℚ)*y.d + y.n*x.d < y.p*x.d + x.n*y.d := by linarith
    exact_mod_cast h'

@[simp] theorem le_iff : x.le y = true ↔ x.val ≤ y.val := by
  rw [← not_lt, ← lt_iff]
  simp [lt, le]

@[simp] theorem val_max : (max x y).val = max x.val y.val := by
  change (bif x.le y then y else x).val = _
  cases h : x.le y
  · exact (max_eq_left (le_of_not_ge (mt (le_iff x y).mpr (by simp [h])))).symm
  · exact (max_eq_right ((le_iff x y).mp h)).symm

@[simp] theorem val_min : (min x y).val = min x.val y.val := by
  change (bif x.le y then x else y).val = _
  cases h : x.le y
  · exact (min_eq_right (le_of_not_ge (mt (le_iff x y).mpr (by simp [h])))).symm
  · exact (min_eq_left ((le_iff x y).mp h)).symm

/-- Avoid cross products when one argument is a small nonnegative integer. -/
def plus (k : ℕ) : Q := ⟨Nat.add (Nat.mul k x.d) x.p, x.n, x.d, x.pos⟩
def scale (k : ℕ) : Q := ⟨Nat.mul k x.p, Nat.mul k x.n, x.d, x.pos⟩
def sq : Q :=
  let a := Nat.add (Nat.sub x.p x.n) (Nat.sub x.n x.p)
  ⟨Nat.mul a a, 0, Nat.mul x.d x.d, Nat.mul_pos x.pos x.pos⟩

def negative : Bool := Nat.blt x.p x.n
def positive : Bool := Nat.blt x.n x.p
def nonneg : Bool := Nat.ble x.n x.p

@[simp] theorem val_plus (k : ℕ) : (x.plus k).val = k + x.val := by
  have hx := x.pos
  simp [val, plus]
  field_simp
  ring

@[simp] theorem val_scale (k : ℕ) : (x.scale k).val = k * x.val := by
  simp [val, scale]
  ring

@[simp] theorem val_sq : x.sq.val = x.val^2 := by
  rcases le_total x.n x.p with h | h
  · simp [val, sq, Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
    ring
  · simp [val, sq, Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
    ring

@[simp] theorem negative_iff : x.negative = true ↔ x.val < 0 := by
  have hd := x.pos
  rw [negative, Nat.blt_eq, val, div_lt_iff₀ (by positivity), zero_mul, sub_neg]
  norm_cast

@[simp] theorem positive_iff : x.positive = true ↔ 0 < x.val := by
  have hd := x.pos
  rw [positive, Nat.blt_eq, val, div_pos_iff_of_pos_right (by positivity), sub_pos]
  norm_cast

@[simp] theorem nonneg_iff : x.nonneg = true ↔ 0 ≤ x.val := by
  rw [← not_lt, ← negative_iff]
  simp [negative, nonneg]

/-- Floor and ceiling of the scaled value, clamped below by zero. -/
def down (k : ℕ) : ℕ := (x.p - x.n) * k / x.d
def upNat (k : ℕ) : ℕ := ((x.p - x.n) * k + x.d - 1) / x.d

private theorem scaled (k : ℕ) :
    (↑((x.p - x.n) * k) : ℚ) / x.d = max 0 ((k : ℚ) * x.val) := by
  have hd := x.pos
  unfold val
  rcases le_total x.n x.p with h | h
  · rw [max_eq_right (mul_nonneg (by positivity) (div_nonneg
      (sub_nonneg.mpr (by exact_mod_cast h)) (by positivity))), Nat.cast_mul, Nat.cast_sub h]
    ring
  · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h)) (by positivity)))]
    simp [Nat.sub_eq_zero_of_le h]

@[simp] theorem down_eq (k : ℕ) : x.down k = ⌊(k : ℚ) * x.val⌋₊ := by
  rw [down, ← Nat.floor_div_eq_div (K := ℚ), scaled]
  rcases le_total 0 ((k : ℚ) * x.val) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, Nat.floor_zero, Nat.floor_of_nonpos h]

@[simp] theorem upNat_eq (k : ℕ) : x.upNat k = ⌈(k : ℚ) * x.val⌉₊ := by
  rw [upNat, ← Nat.ceilDiv_eq_add_pred_div]
  apply eq_of_forall_ge_iff
  intro b
  have he : max 0 ((k : ℚ) * x.val) ≤ (b : ℚ) ↔ (k : ℚ) * x.val ≤ b :=
    max_le_iff.trans (and_iff_right (Nat.cast_nonneg b))
  rw [ceilDiv_le_iff_le_mul x.pos, Nat.ceil_le, ← he]
  have hd := x.pos
  rw [← scaled, div_le_iff₀ (by positivity), mul_comm (b:ℚ)]
  norm_cast

end Q
end Fast
end Segments
