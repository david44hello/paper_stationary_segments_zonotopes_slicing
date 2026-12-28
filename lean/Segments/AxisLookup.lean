-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.AxisEval

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false
namespace Axis



/-- The supporting endpoints used by the calculation increase from 3 to 10. -/
theorem endpoint_strict : StrictMonoOn endpoint unitI := by
  intro x hx y hy hxy
  rw [endpoint,endpoint,div_lt_div_iff₀ (second_pos x) (second_pos y)]
  have h : 0 < 1/6 - 4/45*(x+y) + 1/30*x*y := by
    nlinarith [hx.2,hy.2,mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)]
  unfold mass second
  linarith only [mul_pos (sub_pos.mpr hxy) h]

theorem lower_lt_upper (i : Bracket) : lower i < upper i := by
  have hn : (i.val:ℝ) < 2048 := by exact_mod_cast i.isLt
  have h0 : grid i.val ∈ unitI := by
    unfold grid
    exact ⟨by positivity,by linarith⟩
  apply endpoint_strict h0 (k_mem i)
  unfold k grid
  push_cast
  linarith

/-- A row of the numerical table, including the common factor 1.03. -/
def tableEntry (j : Fin 17) (z ρ : ℝ) :=
  let c := Calc.values j
  let g₀ := (c.zero:ℝ)/10^7
  let gStar := (c.star:ℝ)/10^7
  let gPrime := (c.slope:ℝ)/10^7
  (rows j).β * (ρ-d) +
    if z ≤ zStar then g₀ + (gStar-g₀)*z/zStar else gStar + gPrime*(z-zStar)

theorem entry_eq_of_block (j : Fin 17) (z ρ : ℝ)
    (h : Calc.block (Calc.tab j) 0 11 = Calc.values j) :
    (rows j).value z ρ = tableEntry j z ρ := by
  obtain ⟨h₀,h₁,h₂⟩ := Calc.grid_values j h
  rw [Row.value,h₀,h₁,h₂]
  rfl

namespace Calc

def betaNum : Fin 17 → ℕ :=
  ![8860,7162,5301,4566,3929,3374,2887,2459,1752,2580,1816,1583,1374,1187,351,226,198]

theorem beta_eq (j : Fin 17) : (rows j).β = 103/100*((betaNum j:ℝ)/10000) := by
  fin_cases j <;> rfl

/-- Exact rational evaluation for the rectangular test in §9. -/
def atRow (j : Fin 17) (z ρ : ℚ) : ℚ :=
  let c := values j
  let g₀ := (c.zero:ℚ)/10^7
  let gStar := (c.star:ℚ)/10^7
  let gPrime := (c.slope:ℚ)/10^7
  (103/100*((betaNum j:ℚ)/10000))*(ρ-2/5) +
    if z ≤ 11/200 then g₀ + (gStar-g₀)*z/(11/200) else gStar + gPrime*(z-11/200)

theorem atRow_eq (j : Fin 17) (z ρ : ℚ) :
    (atRow j z ρ:ℝ) = tableEntry j z ρ := by
  unfold atRow tableEntry
  rw [beta_eq]
  dsimp only
  have hz : (z:ℝ) ≤ zStar ↔ z ≤ 11/200 := by
    have hh := Rat.cast_le (K := ℝ) (p := z) (q := 11/200)
    push_cast at hh
    exact hh
  by_cases h : z ≤ 11/200
  · rw [ite_eq_left h,ite_eq_left (hz.mpr h)]
    push_cast
    rfl
  rw [ite_eq_right h,ite_eq_right (mt hz.mp h)]
  push_cast
  rfl

def corner (j : Fin 17) (z ρ : ℚ) : ℤ := ⌈10^11*atRow j z ρ⌉

theorem corner_eq (j : Fin 17) (z ρ : ℚ) :
    corner j z ρ = ⌈10^11*tableEntry j z ρ⌉ := by
  rw [corner, ← Rat.ceil_cast (α := ℝ),← atRow_eq]
  push_cast
  rfl

end Calc

end Axis
end Segments
