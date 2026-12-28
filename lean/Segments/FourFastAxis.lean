-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FourFastLine
public import Segments.Four

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false

-- Minimum of the seventeen affine axis bounds on a common denominator.
namespace FourFast
open Fast Subdivision

namespace Table

open Axis.Calc (values betaNum)

/- In units of 10⁻⁷, a row has the form a*x + b*y + c. The two coefficients
are nonnegative. Add the same offset to each numerator so that comparison
uses only natural numbers, even for signed inputs. -/
def pack (x y : Q) (a : ℕ) (b c : ℤ) : ℕ :=
  let xp := Nat.mul x.p y.d
  let xn := Nat.mul x.n y.d
  let yp := Nat.mul y.p x.d
  let yn := Nat.mul y.n x.d
  let d := Nat.mul x.d y.d
  let u := Nat.add (Nat.mul a xp) (Nat.mul (Nat.sub 10000 a) xn)
  let v := Nat.add (Nat.mul b.toNat yp) (Nat.mul (Nat.sub 24000000 b.toNat) yn)
  Nat.add (Nat.add u v) (Nat.mul (c + 5000000).toNat d)

def unpack (x y : Q) (n : ℕ) : Q :=
  let d := Nat.mul x.d y.d
  let u := Nat.mul 10000 (Nat.mul x.n y.d)
  let v := Nat.mul 24000000 (Nat.mul y.n x.d)
  ⟨n, Nat.add (Nat.add u v) (Nat.mul 5000000 d), Nat.mul 10000000 d,
    Nat.mul_pos (by decide) (Nat.mul_pos x.pos y.pos)⟩

theorem unpack_pack (x y : Q) (a : ℕ) (b c : ℤ)
    (ha : a ≤ 10000) (hb : 0 ≤ b) (hb' : b ≤ 24000000) (hc : -5000000 ≤ c) :
    (unpack x y (pack x y a b c)).val =
      (a * x.val + b * y.val + c) / 10000000 := by
  have hx := x.pos
  have hy := y.pos
  have hb₁ : b.toNat ≤ 24000000 := by omega
  have hb₂ : (b.toNat : ℚ) = b := by exact_mod_cast Int.toNat_of_nonneg hb
  have hc₁ : ((c + 5000000).toNat : ℚ) = (c : ℚ) + 5000000 := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ c + 5000000 by omega)
  simp only [Q.val, unpack, pack, Nat.mul_eq, Nat.add_eq, Nat.sub_eq,
    Nat.cast_add, Nat.cast_mul, Nat.cast_sub ha, Nat.cast_sub hb₁, hb₂, hc₁, Nat.cast_ofNat]
  field_simp
  ring

theorem unpack_mono (x y : Q) : Monotone fun n => (unpack x y n).val := by
  intro m n h
  unfold Q.val unpack
  dsimp only
  exact div_le_div_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr h) le_rfl) (Nat.cast_nonneg _)

def low (z : Q) : Bool := z.le (11 / 200)
def xCoord (h : Q) : Q := (h - 2 / 5).scale 1030
def yCoord (z : Q) : Q := if low z then z / (11 / 200) else z - 11 / 200

def row (z h : Q) (j : Fin 17) : ℕ :=
  let t := values j
  let b := if low z then t.star - t.zero else t.slope
  let c := if low z then t.zero else t.star
  pack (xCoord h) (yCoord z) (betaNum j) b c

private theorem limits : ∀ j : Fin 17,
    betaNum j ≤ 10000 ∧
    0 ≤ (values j).star - (values j).zero ∧ (values j).star - (values j).zero ≤ 24000000 ∧
    0 ≤ (values j).slope ∧ (values j).slope ≤ 24000000 ∧
    -5000000 ≤ (values j).zero ∧ -5000000 ≤ (values j).star := by
  decide +kernel

theorem val_row (z h : Q) (j : Fin 17) :
    (unpack (xCoord h) (yCoord z) (row z h j)).val = Axis.Calc.atRow j z.val h.val := by
  obtain ⟨ha, hb, hb', hd, hd', hc, hc'⟩ := limits j
  by_cases hz : z.val ≤ 11 / 200
  · have hl : low z = true := by simp [low, hz]
    simp only [row, hl, ite_true, unpack_pack _ _ _ _ _ ha hb hb' hc, Axis.Calc.atRow,
      ite_eq_left hz, xCoord, yCoord, Q.val_scale, Q.val_sub, Q.val_div, Q.val_lit, Nat.cast_ofNat,
      Int.cast_sub]
    ring
  · have hl : low z ≠ true := by simp [low, hz]
    simp only [row, ite_eq_right hl, unpack_pack _ _ _ _ _ ha hd hd' hc', Axis.Calc.atRow,
      ite_eq_right hz, xCoord, yCoord, Q.val_scale, Q.val_sub, Q.val_div, Q.val_lit, Nat.cast_ofNat]
    ring

def least (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (f 0) (fun i m =>
    let v := f (Nat.succ i)
    bif Nat.ble m v then m else v) n

theorem least_succ (f : ℕ → ℕ) (n : ℕ) : least f (n+1) = min (least f n) (f (n+1)) := by
  change (bif Nat.ble (least f n) (f (n+1)) then least f n else f (n+1)) = _
  cases e : Nat.ble (least f n) (f (n+1))
  · have hn : ¬least f n ≤ f (n+1) := fun h => Bool.false_ne_true (e.symm.trans (Nat.ble_eq.mpr h))
    exact (min_eq_right (le_of_not_ge hn)).symm
  · exact (min_eq_left (Nat.ble_eq.mp e)).symm

theorem least_le (f : ℕ → ℕ) {i n : ℕ} (hi : i ≤ n) : least f n ≤ f i := by
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hi; exact le_rfl
  | succ n ih =>
    rw [least_succ]
    rcases hi.eq_or_lt with rfl | h
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (ih (Nat.le_of_lt_succ h))

theorem least_mem (f : ℕ → ℕ) (n : ℕ) : ∃ i, least f n = f i := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    rw [least_succ]
    rcases le_total (least f n) (f (n+1)) with h | h
    · rwa [min_eq_left h]
    · exact ⟨n+1, min_eq_right h⟩

def index (i : ℕ) : Fin 17 := ⟨Nat.mod i 17, Nat.mod_lt _ (by decide)⟩

/-- Take the least packed numerator, then round once. -/
def bound (z h : Q) : Q :=
  unpack (xCoord h) (yCoord z) (least (fun i => row z h (index i)) 16)

theorem bound_le (z h : Q) (j : Fin 17) : (bound z h).val ≤ Axis.Calc.atRow j z.val h.val := by
  have hj : index j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have he := least_le (fun i => row z h (index i)) (show j.val ≤ 16 from Nat.le_of_lt_succ j.isLt)
  rw [hj] at he
  rw [← val_row]
  exact unpack_mono _ _ he

theorem bound_mem (z h : Q) : ∃ j, (bound z h).val = Axis.Calc.atRow j z.val h.val := by
  obtain ⟨i, hi⟩ := least_mem (fun i => row z h (index i)) 16
  exact ⟨index i, by rw [bound, hi, val_row]⟩

theorem rounded_eq (z h : Q) :
    ⌈10^11 * (bound z h).val⌉ = Axis.Calc.rounded z.val h.val := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro j _
    exact Int.ceil_mono (mul_le_mul_of_nonneg_left (bound_le z h j) (by positivity))
  · obtain ⟨j, hj⟩ := bound_mem z h
    rw [hj]
    exact Finset.inf'_le (fun i => Axis.Calc.corner i z.val h.val) (Finset.mem_univ j)

end Table

def axisValue (z h : Q) : Q := ceil11 (Table.bound z h)

@[simp] theorem val_axisValue (z h : Q) :
    (axisValue z h).val = Four.axisValue z.val h.val := by
  rw [axisValue, val_ceil11, FourLine.ceil11, Table.rounded_eq, Four.axisValue]

end FourFast
end Segments
