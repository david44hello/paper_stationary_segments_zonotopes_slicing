-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section
namespace Segments
namespace Peak

set_option autoImplicit false

/-! The three signed sums in §9. Each cell uses only natural-number
arithmetic, with the minus sign applied *after* summing the floors for
the linear coefficient. A binary tree keeps the recursion depth small. -/

namespace Grid

def gap (k i : ℕ) : ℕ := 8192 ^ k - i ^ k

/-- Fraction for 1 - q at σ = i / 8192, including its value at σ = 1. -/
def a (i : ℕ) : ℕ := if i = 8192 then 1 else 6 * i ^ 5 * (8192 - i)
def b (i : ℕ) : ℕ := if i = 8192 then 1 else gap 6 i

/-- Fraction for Φ at the larger q of cell i. -/
def phiNum (i : ℕ) : ℕ :=
  let q := b i - a i
  q * (5 * b i + q) ^ 2 * ((8192 - i) ^ 2 * 8192 ^ 2)

def phiDen (i : ℕ) : ℕ := b i ^ 3 * gap 4 i

/-- Multiply Φ by the increment in (1 - q)^k over the cell. -/
def num (k i : ℕ) : ℕ :=
  phiNum i * ((a (i+1) * b i) ^ k - (a i * b (i+1)) ^ k)

def den (k i : ℕ) : ℕ := phiDen i * (b i * b (i+1)) ^ k

def up (n d : ℕ) : ℕ := (100000000000000 * n + d - 1) / d
def down (n d : ℕ) : ℕ := 100000000000000 * n / d

def ticks0 (i : ℕ) : ℕ := up (num 1 i) (den 1 i)
def ticks1 (i : ℕ) : ℕ := down (num 2 i) (den 2 i)
def ticks2 (i : ℕ) : ℕ := up (num 3 i) (den 3 i * 3)

def tree (f : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec f (fun k g i => g i + g (i + 2 ^ k))

theorem tree_eq (f : ℕ → ℕ) (k i : ℕ) :
    tree f k i = ∑ j ∈ Finset.range (2 ^ k), f (i + j) := by
  induction k generalizing i with
  | zero => simp [tree]
  | succ k ih =>
    change tree f k i + tree f k (i + 2 ^ k) = _
    rw [ih, ih, pow_succ, mul_two, Finset.sum_range_add]
    simp only [Nat.add_assoc]

theorem tree13_eq (f : ℕ → ℕ) : (∑ i ∈ Finset.range 8192, f i) = tree f 13 0 := by
  simpa only [zero_add, show 2 ^ 13 = (8192 : ℕ) by decide] using (tree_eq f 13 0).symm

set_option maxHeartbeats 8000000 in
theorem total0 : tree ticks0 13 0 = 17593474747593 * 16 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem total1 : tree ticks1 13 0 = 9803312712597 * 10 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem total2 : tree ticks2 13 0 = 812741225539 * 20 := by decide +kernel

end Grid
end Peak
end Segments
