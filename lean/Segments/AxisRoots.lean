-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.AxisLaw

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false
namespace Axis

/-! The exact outward square-root rounding from Table 8. -/

def down (x : ℝ) : ℝ := (Nat.sqrt ⌊10^18*x⌋₊ : ℝ)/10^9
def up (x : ℝ) : ℝ := down x + 1/10^9
def lo (v p : ℝ) := min 1 (down (p/v))
def hi (v p : ℝ) := min 1 (up (p/v))

variable {x v p : ℝ}

theorem down_nn (x : ℝ) : 0 ≤ down x := by unfold down; positivity

theorem down_sq (hx : 0 ≤ x) : down x ^ 2 ≤ x := by
  have hh : (Nat.sqrt ⌊10^18*x⌋₊ : ℝ)^2 ≤ (⌊10^18*x⌋₊ : ℝ) := by
    exact_mod_cast Nat.sqrt_le' _
  have h := hh.trans (Nat.floor_le (by positivity : 0 ≤ 10^18*x))
  unfold down
  rw [div_pow,div_le_iff₀ (by norm_num),← pow_mul,mul_comm x]
  exact h

theorem sq_up (hx : 0 ≤ x) : x < up x ^ 2 := by
  have hh := (Nat.floor_lt (by positivity : 0 ≤ 10^18*x)).mp
    (Nat.lt_succ_sqrt' ⌊10^18*x⌋₊)
  push_cast at hh
  unfold up down
  rw [← add_div,div_pow,lt_div_iff₀ (by norm_num),← pow_mul,mul_comm x]
  exact hh

theorem lo_mem (v p : ℝ) : lo v p ∈ unitI :=
  ⟨le_min zero_le_one (down_nn _), min_le_left _ _⟩

theorem hi_mem (v p : ℝ) : hi v p ∈ unitI :=
  ⟨le_min zero_le_one (add_nonneg (down_nn _) (by norm_num)), min_le_left _ _⟩

theorem hi_pos (v p : ℝ) : 0 < hi v p :=
  lt_min zero_lt_one (add_pos_of_nonneg_of_pos (down_nn _) (by norm_num))

theorem lo_le (hv : 0 < v) (hp : 0 ≤ p) : v*lo v p^2 ≤ p := by
  rw [mul_comm,← le_div_iff₀ hv]
  exact (pow_le_pow_left₀ (lo_mem v p).1 (min_le_right _ _) 2).trans
    (down_sq (div_nonneg hp hv.le))

theorem lo_pos (hv : 0 < v) (hv' : v ≤ 10) (hp : 1/10 ≤ p) : 0 < lo v p := by
  have h0 : 0 < p := by linarith
  have h : 1/100 ≤ p/v := (le_div_iff₀ hv).mpr (by linarith)
  have hd : 0 < down (p/v) := by
    by_contra! hle
    have hu := sq_up (div_nonneg h0.le hv.le)
    rw [up, le_antisymm hle (down_nn _)] at hu
    linarith
  exact lt_min zero_lt_one hd

theorem le_hi (hv : 0 < v) (hp : 0 ≤ p) : min p v ≤ v*hi v p^2 := by
  unfold hi
  rcases le_total 1 (up (p/v)) with h|h
  · rw [min_eq_left h,one_pow,mul_one]
    exact min_le_right _ _
  rw [min_eq_right h,mul_comm]
  exact (min_le_left _ _).trans ((div_le_iff₀ hv).mp (sq_up (div_nonneg hp hv.le)).le)

theorem hi_eq_one (hv : 0 < v) (hp : v ≤ p) : hi v p = 1 := by
  have h := le_hi hv (hv.le.trans hp)
  rw [min_eq_right hp] at h
  have ht := hi_mem v p
  by_contra he
  have hl := lt_of_le_of_ne ht.2 he
  have hlt := pow_lt_pow_left₀ hl ht.1 (show 2 ≠ (0:ℕ) by decide)
  exact h.not_gt (by simpa using mul_lt_mul_of_pos_left hlt hv)

end Axis
end Segments
