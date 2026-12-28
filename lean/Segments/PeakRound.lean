-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PeakSum
public import Segments.PeakGrid

@[expose] public section
noncomputable section
namespace Segments
namespace Peak

set_option autoImplicit false

open Set MeasureTheory

/-! Matching the integer calculation to the signed, rounded integrals of
the step majorant in §9. Index 1 is the constant term in `atom`, index 2
the magnitude of the linear term, and index 3 three times the quadratic
term. -/

def I0 : ℝ := 17593474747593 / 6250000000000
def I1 : ℝ := -9803312712597 / 10^13
def I2 : ℝ := 812741225539 / (5 * 10^12)

namespace Grid

variable {i : ℕ}

private theorem gap_pos {k : ℕ} (hk : 0 < k) (hi : i < 8192) : 0 < gap k i :=
  Nat.sub_pos_of_lt (pow_lt_pow_left₀ hi (Nat.zero_le i) hk.ne')

theorem b_pos (hi : i ≤ 8192) : 0 < b i := by
  unfold b
  split
  · exact Nat.one_pos
  · exact gap_pos (by decide) (by omega)

theorem den_pos (k : ℕ) (hi : i < 8192) : 0 < den k i :=
  Nat.mul_pos (Nat.mul_pos (pow_pos (b_pos hi.le) _) (gap_pos (by decide) hi))
    (pow_pos (Nat.mul_pos (b_pos hi.le) (b_pos (Nat.succ_le_of_lt hi))) _)

private theorem gap_cast (k : ℕ) (hi : i ≤ 8192) :
    (gap k i : ℝ) = 8192 ^ k * (Pair.geom k (i / 8192) * (1 - i / 8192 : ℝ)) := by
  rw [gap, Nat.cast_sub (Nat.pow_le_pow_left hi k), Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, Pair.geom_mul, div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (by positivity)]

theorem complement_eq (hi : i ≤ 8192) :
    1 - q i = (a i : ℝ) / b i := by
  rcases hi.eq_or_lt with rfl | hi
  · norm_num [q, Pair.Q_one, a, b]
  have hg := Pair.geom_pos (by decide : 0 < 6) (grid_mem hi.le).1
  have hb : (0 : ℝ) < b i := by exact_mod_cast b_pos hi.le
  rw [eq_div_iff hb.ne', q, Pair.Q, sub_sub_cancel, b, ite_eq_right hi.ne,
    gap_cast 6 hi.le, a, ite_eq_right hi.ne]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hi.le, Nat.cast_ofNat]
  norm_num
  field_simp
  ring

private theorem factor_eq (hi : i < 8192) :
    Pair.factor 4 (i / 8192 : ℝ) =
      (((8192 - i) ^ 2 * 8192 ^ 2 : ℕ) : ℝ) / gap 4 i := by
  have hg := Pair.geom_pos (by decide : 0 < 4) (grid_mem hi.le).1
  have hd : (0 : ℝ) < gap 4 i := by exact_mod_cast gap_pos (by decide) hi
  rw [eq_div_iff hd.ne', Pair.factor, gap_cast 4 hi.le]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hi.le, Nat.cast_ofNat]
  field_simp

theorem phi_eq (hi : i < 8192) :
    Pair.Phi 4 (q i) = (phiNum i : ℝ) / phiDen i := by
  have hb : (0 : ℝ) < b i := by exact_mod_cast b_pos hi.le
  have hf : (0 : ℝ) < gap 4 i := by exact_mod_cast gap_pos (by decide) hi
  have hab : a i ≤ b i := by
    have h : (a i : ℝ) / b i ≤ 1 := by
      rw [← complement_eq hi.le]
      exact sub_le_self _ (Pair.Q_mem 4 (grid_mem hi.le)).1
    exact Nat.cast_le.mp ((div_le_one hb).mp h)
  have hq : Pair.Q 4 (i / 8192 : ℝ) = ((b i - a i : ℕ) : ℝ) / b i := by
    rw [Nat.cast_sub hab, sub_div, div_self hb.ne', ← complement_eq hi.le, sub_sub_cancel]
    rfl
  rw [q, Pair.Phi_Q 4 (grid_mem hi.le), hq, factor_eq hi, phiNum, phiDen]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  ring

theorem atom_eq (k : ℕ) (hi : i < 8192) :
    atom k i = (num k i : ℝ) / den k i := by
  have hi' : i + 1 ≤ 8192 := hi
  have hb : (0 : ℝ) < b i := by exact_mod_cast b_pos hi.le
  have hd : (0 : ℝ) < b (i+1) := by exact_mod_cast b_pos hi'
  have hstep := sub_le_sub_left (q_step hi).le (1 : ℝ)
  rw [complement_eq hi.le, complement_eq hi', div_le_div_iff₀ hb hd] at hstep
  have hs : a i * b (i+1) ≤ a (i+1) * b i := by exact_mod_cast hstep
  have he : (1 - q (i+1)) ^ k - (1 - q i) ^ k =
      ((((a (i+1) * b i) ^ k - (a i * b (i+1)) ^ k : ℕ)) : ℝ) /
        ((b i * b (i+1) : ℕ) : ℝ) ^ k := by
    rw [complement_eq hi', complement_eq hi.le, Nat.cast_sub (Nat.pow_le_pow_left hs k)]
    simp only [Nat.cast_pow, Nat.cast_mul, div_pow, mul_pow]
    field_simp
  rw [atom, phi_eq hi, he, num, den, Nat.cast_mul (phiNum i), Nat.cast_mul (phiDen i),
    Nat.cast_pow, div_mul_div_comm]

private theorem rounded_up (n d : ℕ) (hd : 0 < d) :
    rounded ((n : ℝ) / d) = (up n d : ℝ) / 100000000000000 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have he : up n d = ⌈100000000000000 * ((n : ℝ) / d)⌉₊ := by
    apply eq_of_forall_ge_iff
    intro k
    rw [up, ← Nat.ceilDiv_eq_add_pred_div, ceilDiv_le_iff_le_mul hd, Nat.ceil_le,
      ← mul_div_assoc, div_le_iff₀ hd', mul_comm d k]
    norm_cast
  rw [rounded, he, natCast_ceil_eq_intCast_ceil (by positivity)]

private theorem rounded_neg (n d : ℕ) :
    rounded (-((n : ℝ) / d)) = -((down n d : ℝ) / 100000000000000) := by
  have he : down n d = ⌊100000000000000 * ((n : ℝ) / d)⌋₊ := by
    rw [← mul_div_assoc, ← Nat.cast_ofNat (R := ℝ) (n := 100000000000000),
      ← Nat.cast_mul, Nat.floor_div_eq_div]
    rfl
  rw [rounded, mul_neg, Int.ceil_neg, Int.cast_neg, neg_div, he,
    natCast_floor_eq_intCast_floor (by positivity)]

theorem rounded0_eq (hi : i < 8192) :
    rounded (atom 1 i) = (ticks0 i : ℝ) / 100000000000000 := by
  rw [atom_eq 1 hi, rounded_up _ _ (den_pos 1 hi)]
  rfl

/-- The odd coefficient is negative. Its upward rounding is minus
the floor of the positive magnitude, including the integral case. -/
theorem rounded1_eq (hi : i < 8192) :
    rounded (-atom 2 i) = -((ticks1 i : ℝ) / 100000000000000) := by
  rw [atom_eq 2 hi, rounded_neg]
  rfl

theorem rounded2_eq (hi : i < 8192) :
    rounded (atom 3 i / 3) = (ticks2 i : ℝ) / 100000000000000 := by
  have he : atom 3 i / 3 = (num 3 i : ℝ) / ((den 3 i * 3 : ℕ) : ℝ) := by
    rw [atom_eq 3 hi, div_div, Nat.cast_mul, Nat.cast_ofNat]
  rw [he, rounded_up _ _ (Nat.mul_pos (den_pos 3 hi) (by decide))]
  rfl

end Grid

open Grid

theorem I0_eq_sum :
    I0 = ∑ i ∈ Finset.range 8192, rounded (contribution 0 i) := by
  simp only [contribution_zero]
  trans ∑ i ∈ Finset.range 8192, (ticks0 i : ℝ) / 100000000000000
  · rw [← Finset.sum_div, ← Nat.cast_sum, tree13_eq, total0]
    norm_num [I0]
  exact Finset.sum_congr rfl fun _ hi => (rounded0_eq (Finset.mem_range.mp hi)).symm

theorem I1_eq_sum :
    I1 = ∑ i ∈ Finset.range 8192, rounded (contribution 1 i) := by
  simp only [contribution_one]
  trans ∑ i ∈ Finset.range 8192, -((ticks1 i : ℝ) / 100000000000000)
  · rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Nat.cast_sum, tree13_eq, total1]
    norm_num [I1]
  exact Finset.sum_congr rfl fun _ hi => (rounded1_eq (Finset.mem_range.mp hi)).symm

theorem I2_eq_sum :
    I2 = ∑ i ∈ Finset.range 8192, rounded (contribution 2 i) := by
  simp only [contribution_two]
  trans ∑ i ∈ Finset.range 8192, (ticks2 i : ℝ) / 100000000000000
  · rw [← Finset.sum_div, ← Nat.cast_sum, tree13_eq, total2]
    norm_num [I2]
  exact Finset.sum_congr rfl fun _ hi => (rounded2_eq (Finset.mem_range.mp hi)).symm

/-- The weighted quadrature of §9, with z = m_c δ. -/
theorem integral_le {z : ℝ} (hz : 0 ≤ z) :
    (∫ q in Icc 0 1, Pair.Phi 4 q * (1 - z * (1 - q)) ^ 2) ≤
      I0 + I1 * z + I2 * z^2 := by
  rw [I0_eq_sum, I1_eq_sum, I2_eq_sum, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simpa only [contribution_zero, contribution_one, contribution_two] using integral_le_grid hz

end Peak
end Segments
