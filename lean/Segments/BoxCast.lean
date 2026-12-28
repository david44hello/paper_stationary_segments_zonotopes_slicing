-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.BoxDefs

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false
namespace Box

-- Sound rounding and transfer of the rational test.

def Rounds.toReal (w : Rounds ℚ) : Rounds ℝ := ⟨w.sqrtMK, w.m, w.sn, w.r⟩

namespace Data

/-- The strict extra unit in the paper's definition covers the fractional
part lost by taking the natural floor before the integer square root. -/
theorem lt_up_sq (a : ℚ) : a < up a ^ 2 := by
  have ht := Nat.lt_of_floor_lt (a := 10000000000000000 * a)
    (Nat.lt_succ_sqrt' ⌊10000000000000000 * a⌋₊)
  push_cast at ht
  unfold up
  rw [div_pow, lt_div_iff₀ (by norm_num)]
  linarith only [ht]

theorem sqrt_le_up (a : ℚ) : Real.sqrt a ≤ up a := by
  refine Real.sqrt_le_iff.mpr ⟨?_, ?_⟩
  · unfold up
    positivity
  · exact_mod_cast (lt_up_sq a).le

theorem le_ceil10 (a : ℚ) : a ≤ ceil10 a := by
  unfold ceil10
  rw [le_div_iff₀ (by norm_num), mul_comm]
  exact Nat.le_ceil _

variable (p : Data ℚ) (v : Rounds ℚ)

theorem cast_Mplus : p.toReal.Mplus = (p.Mplus : ℝ) := by
  simp only [Mplus, Llo, Tlo, Thi, toReal]
  push_cast
  rfl

theorem cast_Splus : p.toReal.Splus = (p.Splus : ℝ) := by
  simp only [Splus, Llo, Tlo, Thi, toReal]
  push_cast
  rfl

theorem cast_K (a : ℚ) : K (a : ℝ) = (↑(K a) : ℝ) := by
  unfold K ratio
  push_cast
  rfl

theorem cast_fourth (a : ℚ) : fourth (a : ℝ) = (↑(fourth a) : ℝ) := by
  unfold fourth
  push_cast
  rfl

theorem cast_Nplus (a : ℚ) : p.toReal.Nplus a = (p.Nplus a : ℝ) := by
  simp only [Nplus, Dstar, Llo, K, eta, ratio, toReal]
  push_cast
  rfl

theorem cast_Gminus : p.toReal.Gminus = (p.Gminus : ℝ) := by
  simp only [Gminus, Y0, tail, C0, toReal]
  push_cast
  rfl

theorem cast_sufficient : p.toReal.sufficient v.toReal = (p.sufficient v : ℝ) := by
  unfold sufficient
  rw [cast_Mplus]
  simp only [Lhi, Llo, toReal, Rounds.toReal]
  push_cast
  rfl

theorem cast_invcost : p.toReal.invcost v.toReal = (p.invcost v : ℝ) := by
  simp only [invcost, NzeroPlus, Dstar, Llo, K, eta, ratio, toReal, Rounds.toReal]
  push_cast
  rfl

theorem cast_hermitePass (b : ℚ) :
    p.toReal.HermitePass v.toReal b ↔ p.HermitePass v b := by
  have hB : B0 p.toReal.h v.toReal.r b = (↑(B0 p.h v.r b) : ℝ) := by
    simp only [B0, A0, truncF, derivF, toReal, Rounds.toReal]
    push_cast
    rfl
  have hC : Cstar p.toReal.h v.toReal.r b = (↑(Cstar p.h v.r b) : ℝ) := by
    simp only [Cstar, A0, truncF, derivF, toReal, Rounds.toReal]
    push_cast
    rfl
  have hh : p.toReal.hermite v.toReal b = (p.hermite v b : ℝ) := by
    simp only [hermite, hB, hC, cast_Mplus]
    simp only [A0, truncF, derivF, NzeroPlus, Dstar,
      Llo, K, eta, ratio, tail, C0, toReal, Rounds.toReal]
    push_cast
    rfl
  simp only [HermitePass, hB, hC, hh, cast_Gminus]
  norm_cast

theorem cast_test : p.toReal.Test v.toReal ↔ p.Test v := by
  have hl : p.toReal.Tlo = (p.Tlo : ℝ) := by
    simp only [Tlo, toReal]
    push_cast
    rfl
  have hh : p.toReal.Thi = (p.Thi : ℝ) := by
    simp only [Thi, toReal]
    push_cast
    rfl
  have hb : bmax v.toReal.r = (↑(bmax v.r) : ℝ) := by
    simp only [bmax, Rounds.toReal]
    push_cast
    rfl
  have h₀ := cast_hermitePass p v 0
  rw [Rat.cast_zero] at h₀
  simp only [Test, hl, hh, cast_Mplus, cast_Splus, cast_Gminus, cast_sufficient, cast_invcost,
    hb, h₀, cast_hermitePass]
  simp only [Rounds.toReal]
  rw [cast_Nplus]
  simp only [toReal]
  have hr : (3 : ℝ) / 5 = ↑((3 : ℚ) / 5) := by norm_num
  rw [hr]
  norm_cast

/-- No rounding assumptions are required when using `Accept`. -/
theorem rounded (hx : 0 ≤ p.toReal.xhi) : p.toReal.Rounded p.rounds.toReal := by
  constructor
  · rw [cast_Mplus]
    change Real.sqrt ((p.Mplus : ℝ) * K (p.h : ℝ)) ≤ (up (p.Mplus * K p.h) : ℝ)
    rw [cast_K, ← Rat.cast_mul]
    exact sqrt_le_up _
  · rw [cast_Mplus]
    exact sqrt_le_up _
  · change Real.sqrt (p.toReal.Splus * p.toReal.Nplus (p.rounds.sqrtMK : ℝ)) ≤ _
    rw [cast_Splus, cast_Nplus, ← Rat.cast_mul]
    exact sqrt_le_up _
  · change (p.xhi : ℝ) * Real.sqrt (fourth (p.h : ℝ)) ≤
      (ceil10 (p.xhi * up (fourth p.h)) : ℝ)
    rw [cast_fourth]
    change 0 ≤ (p.xhi : ℝ) at hx
    refine (mul_le_mul_of_nonneg_left (sqrt_le_up _) hx).trans ?_
    exact_mod_cast le_ceil10 (p.xhi * up (fourth p.h))

end Data

end Box
end Segments
