-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PairGrid

@[expose] public section
noncomputable section
namespace Segments
namespace ThreePair

set_option autoImplicit false
open Set MeasureTheory

/-! Integer upper sums in the σ variable of Section 7. -/

private def den (i : ℕ) : ℕ :=
  1024^4 + i*1024^3 + i^2*1024^2 + i^3*1024 + i^4

private def num (i : ℕ) : ℕ := den i - 5*i^4

private def fd (i : ℕ) : ℕ := 1024^2 + i*1024 + i^2

private def top (i : ℕ) : ℕ :=
  num i * (4*den i + num i)^2 * ((1024-i)*1024) *
    (num i*den (i+1) - num (i+1)*den i)

private def bot (i : ℕ) : ℕ := den i^4 * fd i * den (i+1)

private def up (i : ℕ) : ℕ := top i * 100000000000 / bot i + 1

private def total : ℕ → ℕ
  | 0 => 0
  | n+1 => total n + up n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem total_eq : total 1024 = 263617415207 := by decide +kernel

private theorem den_pos (i : ℕ) : 0 < (den i : ℝ) := by
  unfold den
  positivity

private theorem q_eq (i : ℕ) (hi : i ≤ 1024) :
    Pair.Q 3 (i/1024 : ℝ) = (num i : ℝ) / den i := by
  have hd := den_pos i
  have he : Pair.Q 3 (i/1024 : ℝ) = ((den i : ℝ) - 5*i^4)/den i := by
    have hg : Pair.geom (3+2) (i/1024 : ℝ) = (den i : ℝ)/1024^4 := by
      norm_num [Pair.geom, Finset.sum_range_succ, den]
      ring
    rw [Pair.Q, hg]
    push_cast
    field_simp
    ring
  have hq := (Pair.Q_mem 3 (show (i/1024 : ℝ) ∈ Icc 0 1 from
    ⟨by positivity, (div_le_one (by norm_num)).mpr (by exact_mod_cast hi)⟩)).1
  rw [he] at hq
  have hh : 5*(i:ℝ)^4 ≤ den i := by linarith only [(le_div_iff₀ hd).mp hq]
  rw [he, num, Nat.cast_sub (by exact_mod_cast hh)]
  push_cast
  rfl

private theorem factor_eq (i : ℕ) (hi : i ≤ 1024) :
    Pair.factor 3 (i/1024 : ℝ) = (((1024-i)*1024 : ℕ) : ℝ) / fd i := by
  have hg : Pair.geom 3 (i/1024 : ℝ) = (fd i : ℝ)/1024^2 := by
    norm_num [Pair.geom, Finset.sum_range_succ, fd]
    ring
  rw [Pair.factor, hg, Nat.cast_mul, Nat.cast_sub hi, div_div_eq_mul_div]
  push_cast
  ring

private theorem term_eq (i : ℕ) (hi : i < 1024) :
    Pair.upperTerm 3 (i/1024 : ℝ) ((i+1 : ℝ)/1024) = (top i : ℝ)/bot i := by
  have hi' : i + 1 ≤ 1024 := hi
  have hd := den_pos i
  have hj := den_pos (i+1)
  have hf : 0 < (fd i : ℝ) := by unfold fd; positivity
  have hq := (Pair.Q_strictAntiOn 3).antitoneOn
    (show (i/1024 : ℝ) ∈ Icc 0 1 from ⟨by positivity, (div_le_one (by norm_num)).mpr
      (by exact_mod_cast hi.le)⟩)
    (show (((i+1 : ℕ) : ℝ)/1024) ∈ Icc 0 1 from ⟨by positivity, (div_le_one (by norm_num)).mpr
      (by exact_mod_cast hi')⟩)
    (by gcongr; omega)
  rw [q_eq _ hi.le, q_eq _ hi', div_le_div_iff₀ hj hd] at hq
  have hc : num (i+1)*den i ≤ num i*den (i+1) := by exact_mod_cast hq
  rw [Pair.upperTerm, show (i : ℝ) + 1 = ((i + 1 : ℕ) : ℝ) by simp, q_eq _ hi.le, q_eq _ hi',
    factor_eq _ hi.le, top, bot]
  simp only [Nat.cast_sub hc, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow]
  field_simp
  ring

private theorem term_le (i : ℕ) (hi : i < 1024) :
    Pair.upperTerm 3 (i/1024 : ℝ) ((i+1 : ℝ)/1024) ≤ (up i : ℝ)/100000000000 := by
  have hb : 0 < bot i := by unfold bot den fd; positivity
  have hw : top i * 100000000000 < up i * bot i :=
    (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  rw [term_eq i hi, div_le_div_iff₀ (by exact_mod_cast hb) (by norm_num)]
  exact_mod_cast hw.le

private theorem sum_up (n : ℕ) :
    (∑ i ∈ Finset.range n, (up i : ℝ)/100000000000) = (total n : ℝ)/100000000000 := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [Finset.sum_range_succ, ih, total, Nat.cast_add, add_div]

/-- The integral in the three-dimensional full-pairing estimate. -/
theorem integral_Phi_rounded : (∫ q in Icc 0 1, Pair.Phi 3 q) ≤
    263617415207 / 100000000000 := by
  have h := Pair.integral_Phi_le_rounded (n := 3) (N := 1024) (by decide) (by decide)
    (fun i => (up i : ℝ)/100000000000) (by norm_num; exact term_le)
  rw [sum_up, total_eq, Nat.cast_ofNat] at h
  exact h

theorem integral_Phi_lt : (∫ q in Icc 0 1, Pair.Phi 3 q) < 2.64 :=
  integral_Phi_rounded.trans_lt (by norm_num)

theorem integral_Phi_le : (∫ q in Icc 0 1, Pair.Phi 3 q) ≤ 2.64 :=
  integral_Phi_lt.le

end ThreePair
end Segments

