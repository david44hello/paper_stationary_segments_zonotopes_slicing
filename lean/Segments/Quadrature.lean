-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PairGrid

@[expose] public section
noncomputable section
namespace Segments
namespace Pair

set_option autoImplicit false
open Set MeasureTheory

/-! §6. We accumulate integer multiples of 10⁻¹⁰. At each grid point below 1,
multiplication by 1 - σ turns the geometric sums into power differences.
Only the proof uses sums over finite sets. -/

namespace Quadrature

def gap (k i : ℕ) : ℕ := 256 ^ k - i ^ k

/-- The endpoint σ = 1 uses the fraction 0 / 1 for Q. -/
def qDen (n i : ℕ) : ℕ := if i = 256 then 1 else gap (n + 2) i

def qNum (n i : ℕ) : ℕ := gap (n + 2) i - (n + 2) * i ^ (n + 1) * (256 - i)

def fDen (n i : ℕ) : ℕ := 256 ^ 2 * gap n i

def fNum (n i : ℕ) : ℕ := (256 - i) ^ 2 * 256 ^ n

/-- Numerator and denominator of Φ at the left endpoint times the drop in Q. -/
def cellNum (n i : ℕ) : ℕ :=
  let a := qNum n i
  let b := qDen n i
  a * ((n + 1) * b + a) ^ 2 * fNum n i * (a * qDen n (i + 1) - qNum n (i + 1) * b)

def cellDen (n i : ℕ) : ℕ := qDen n i ^ 4 * fDen n i * qDen n (i + 1)

/-- Ceiling in units of 10⁻¹⁰, taken before summation. -/
def ticks (n i : ℕ) : ℕ :=
  let d := cellDen n i
  (10000000000 * cellNum n i + d - 1) / d

def total (n : ℕ) : ℕ → ℕ := Nat.rec 0 (fun i acc => acc + ticks n i)

end Quadrature

/-- The 256-cell upper bound Iₙ of §6. -/
def Iq (n : ℕ) : ℚ := (Quadrature.total n 256 : ℚ) / 10000000000

namespace Quadrature

variable {n i : ℕ}

private theorem grid_mem (hi : i ≤ 256) : (i : ℝ) / 256 ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, (div_le_one (by norm_num : (0:ℝ) < 256)).mpr ?_⟩
  exact_mod_cast hi

private theorem gap_pos (hn : 0 < n) (hi : i < 256) : 0 < gap n i :=
  Nat.sub_pos_of_lt (pow_lt_pow_left₀ hi (Nat.zero_le i) hn.ne')

theorem qDen_pos (n : ℕ) (hi : i ≤ 256) : 0 < qDen n i := by
  unfold qDen
  split
  · exact Nat.one_pos
  · exact gap_pos (by omega) (by omega)

theorem fDen_pos (hn : 0 < n) (hi : i < 256) : 0 < fDen n i :=
  Nat.mul_pos (by decide) (gap_pos hn hi)

theorem cellDen_pos (hn : 0 < n) (hi : i < 256) : 0 < cellDen n i :=
  Nat.mul_pos (Nat.mul_pos (pow_pos (qDen_pos n hi.le) _) (fDen_pos hn hi))
    (qDen_pos n (Nat.succ_le_of_lt hi))

private theorem gap_cast (k : ℕ) (hi : i ≤ 256) :
    (gap k i : ℝ) = 256 ^ k * (geom k (i / 256) * (1 - i / 256 : ℝ)) := by
  rw [gap, Nat.cast_sub (Nat.pow_le_pow_left hi k), Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, geom_mul, div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (by positivity)]

/-- Check the subtraction before passing from a difference in ℝ to one in ℕ. -/
private theorem nat_fraction {x : ℝ} {a b d : ℕ} (hx : 0 ≤ x) (hd : 0 < d)
    (h : x * d = (a : ℝ) - b) : x = ((a - b : ℕ) : ℝ) / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hab : (b : ℝ) ≤ a := sub_nonneg.mp (h ▸ mul_nonneg hx hd'.le)
  rw [Nat.cast_sub (Nat.cast_le.mp hab), eq_div_iff hd'.ne']
  exact h

theorem Q_eq (n : ℕ) (hi : i ≤ 256) :
    Q n (i / 256 : ℝ) = (qNum n i : ℝ) / qDen n i := by
  rcases hi.eq_or_lt with rfl | h
  · simp [qNum, qDen, gap, Q_one]
  have hg := geom_pos (by omega : 0 < n + 2) (grid_mem h.le).1
  apply nat_fraction (Q_mem n (grid_mem h.le)).1 (qDen_pos n h.le)
  rw [qDen, ite_eq_right h.ne, gap_cast _ h.le, Q, sub_mul, one_mul]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_sub h.le, Nat.cast_ofNat]
  congr 1
  rw [div_pow, pow_succ (256 : ℝ) (n + 1)]
  field_simp

theorem factor_eq (hn : 0 < n) (hi : i < 256) :
    factor n (i / 256 : ℝ) = (fNum n i : ℝ) / fDen n i := by
  have hg := geom_pos hn (grid_mem hi.le).1
  have hd : (0 : ℝ) < fDen n i := by exact_mod_cast fDen_pos hn hi
  rw [eq_div_iff hd.ne', factor, fDen, Nat.cast_mul, gap_cast _ hi.le, fNum]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hi.le, Nat.cast_ofNat]
  field_simp

theorem cell_eq (hn : 0 < n) (hi : i < 256) :
    upperTerm n (i / 256 : ℝ) ((i + 1 : ℝ) / 256) =
      (cellNum n i : ℝ) / cellDen n i := by
  have hi' : i + 1 ≤ 256 := hi
  have hb : (0 : ℝ) < qDen n i := by exact_mod_cast qDen_pos n hi.le
  have hd : (0 : ℝ) < qDen n (i + 1) := by exact_mod_cast qDen_pos n hi'
  have hf : (0 : ℝ) < fDen n i := by exact_mod_cast fDen_pos hn hi
  have hq := Q_strictAntiOn n (grid_mem hi.le) (grid_mem hi')
    (div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self i)) (by norm_num))
  rw [Q_eq n hi', Q_eq n hi.le, div_lt_div_iff₀ hd hb] at hq
  have hs : qNum n (i + 1) * qDen n i ≤ qNum n i * qDen n (i + 1) := by
    exact_mod_cast hq.le
  rw [← Nat.cast_succ, upperTerm, Q_eq n hi.le, Q_eq n hi', factor_eq hn hi]
  simp only [cellNum, cellDen, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub hs]
  field_simp

/-- Each integer is exactly the ceiling of the scaled real product. -/
theorem ticks_eq (hn : 0 < n) (hi : i < 256) :
    ticks n i = ⌈10000000000 * upperTerm n (i / 256 : ℝ) ((i + 1 : ℝ) / 256)⌉₊ := by
  have hd := cellDen_pos hn hi
  have hd' : (0 : ℝ) < cellDen n i := by exact_mod_cast hd
  apply eq_of_forall_ge_iff
  intro k
  rw [ticks, ← Nat.ceilDiv_eq_add_pred_div, ceilDiv_le_iff_le_mul hd, Nat.ceil_le,
    cell_eq hn hi, ← mul_div_assoc, div_le_iff₀ hd', mul_comm (cellDen n i) k]
  norm_cast

theorem upperTerm_le_ticks (hn : 0 < n) (hi : i < 256) :
    upperTerm n (i / 256 : ℝ) ((i + 1 : ℝ) / 256) ≤ (ticks n i : ℝ) / 10000000000 := by
  rw [ticks_eq hn hi, le_div_iff₀ (by norm_num), mul_comm]
  exact Nat.le_ceil _

theorem total_eq (n k : ℕ) : total n k = ∑ i ∈ Finset.range k, ticks n i := by
  induction k with
  | zero =>
    rw [Finset.sum_range_zero]
    rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

end Quadrature

theorem Iq_eq_sum (n : ℕ) :
    (Iq n : ℝ) = ∑ i ∈ Finset.range 256, (Quadrature.ticks n i : ℝ) / 10000000000 := by
  rw [Iq, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Quadrature.total_eq,
    Nat.cast_sum, Finset.sum_div]

/-- The exact sum prescribed by §6, with a separate upward rounding in each cell. -/
theorem Iq_eq_ceil_sum {n : ℕ} (hn : 0 < n) :
    (Iq n : ℝ) = ∑ i ∈ Finset.range 256,
      (⌈10000000000 * upperTerm n (i / 256 : ℝ) ((i + 1 : ℝ) / 256)⌉₊ : ℝ) / 10000000000 := by
  rw [Iq_eq_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Quadrature.ticks_eq hn (Finset.mem_range.mp hi)]

theorem integral_le_Iq {n : ℕ} (hn : 0 < n) :
    (∫ q in Icc (0 : ℝ) 1, Phi n q) ≤ (Iq n : ℝ) := by
  rw [Iq_eq_sum]
  apply integral_Phi_le_rounded hn (by decide : 0 < 256)
  intro i hi
  simpa only [Nat.cast_ofNat] using Quadrature.upperTerm_le_ticks hn hi

end Pair
end Segments
