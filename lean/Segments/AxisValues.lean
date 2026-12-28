-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.AxisLookup
public import Segments.AxisValuesA
public import Segments.AxisValuesB

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false
namespace Axis

/-! Optional numerical form of Lemma 8.1. The main theorem in `Segments.Axis`
uses only real arithmetic and finite maxima. Here the kernel evaluates all
17 × 2048 triples to obtain the concrete coefficients for §9. -/

theorem Calc.all_blocks (j : Fin 17) :
    Calc.block (Calc.tab j) 0 11 = Calc.values j := by
  fin_cases j
  · exact Calc.certify0
  · exact Calc.certify1
  · exact Calc.certify2
  · exact Calc.certify3
  · exact Calc.certify4
  · exact Calc.certify5
  · exact Calc.certify6
  · exact Calc.certify7
  · exact Calc.certify8
  · exact Calc.certify9
  · exact Calc.certify10
  · exact Calc.certify11
  · exact Calc.certify12
  · exact Calc.certify13
  · exact Calc.certify14
  · exact Calc.certify15
  · exact Calc.certify16

theorem coefficients (j : Fin 17) :
    (rows j).g₀ = ((Calc.values j).zero:ℝ)/10^7 ∧
    (rows j).gStar = ((Calc.values j).star:ℝ)/10^7 ∧
    (rows j).gPrime = ((Calc.values j).slope:ℝ)/10^7 :=
  Calc.grid_values j (Calc.all_blocks j)

theorem r_axis_eq_table (z ρ : ℝ) :
    r_axis z ρ = Finset.univ.inf' Finset.univ_nonempty (fun j => tableEntry j z ρ) := by
  have he (j : Fin 17) : (rows j).value z ρ = tableEntry j z ρ :=
    entry_eq_of_block j z ρ (Calc.all_blocks j)
  simp_rw [r_axis,he]

theorem r_axis_le_entry (z ρ : ℝ) (j : Fin 17) :
    r_axis z ρ ≤ tableEntry j z ρ :=
  (r_axis_le_row z ρ j).trans_eq (entry_eq_of_block j z ρ (Calc.all_blocks j))

/-- The example in the paper, starting with 3766. -/
theorem row_3766 :
    (rows 6).g₀ = -31083/5000000 ∧
    (rows 6).gStar = 339039/5000000 ∧
    (rows 6).gPrime = 112793/80000 := by
  obtain ⟨h₀,h₁,h₂⟩ := coefficients 6
  rw [h₀,h₁,h₂]
  rw [show (Calc.values 6).zero = -62166 by rfl,show (Calc.values 6).star = 678078 by rfl,
    show (Calc.values 6).slope = 14099125 by rfl]
  norm_num

namespace Calc

/-- Integer units of 10⁻¹¹. Only the seventeen coefficient triples are
needed when repeatedly evaluating the bound. -/
def rounded (z ρ : ℚ) : ℤ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => corner j z ρ)

theorem rounded_eq (z ρ : ℚ) : rounded z ρ = ⌈10^11*r_axis z ρ⌉ := by
  apply le_antisymm
  · obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j => tableEntry j (z:ℝ) (ρ:ℝ))
    rw [r_axis_eq_table,he,← corner_eq]
    exact Finset.inf'_le (fun i => corner i z ρ) hj
  apply Finset.le_inf'
  intro j _
  rw [corner_eq]
  exact Int.ceil_mono (mul_le_mul_of_nonneg_left (r_axis_le_entry _ _ _) (by positivity))

end Calc

open Chord Chord.Stats

/-- Drop-in spectral bound for rational upper endpoints in §9. -/
theorem eigenvalue_rounded {Q : Set Space} {m r : Space → ℝ} {b : ℝ}
    (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hi : cov (band Q m r) = 1) (hl : ∀ x ∈ Q, 1-High.D (3+1) ≤ R Q r x)
    {zHi ρHi : ℚ} (hz : z Q r ≤ (zHi:ℝ)) (hρ : R Q r 0 ≤ (ρHi:ℝ)) (i : Fin 3) :
    Spectral.q hd.body.cov_posDef i ≤ (Calc.rounded zHi ρHi:ℝ)/10^11 := by
  rw [Calc.rounded_eq]
  exact eigenvalue_corner hd hb hK hi hl hz hρ i

end Axis
end Segments
