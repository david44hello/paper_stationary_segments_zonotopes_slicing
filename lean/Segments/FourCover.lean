-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Subdivision

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

set_option autoImplicit false

namespace Four

/-- Interior peak bisections retain both closed halves. -/
def bisect (check : ℚ → ℚ → Bool) : ℕ → ℚ → ℚ → Bool
  | 0, l, h => check l h
  | n+1, l, h => if check l h then true else
      let m := (l+h)/2
      bisect check n l m && bisect check n m h

/-- First test the full peak interval. The optional cut marks the transition
between the two choices for the radial parameter. -/
def peaks (check : ℚ → ℚ → Bool) (l : ℚ) : Bool :=
  check l (14/5) || (decide (l < 139/100) && check (139/100) (14/5) &&
    bisect check 14 l (139/100))

variable {check : ℚ → ℚ → Bool} {l h : ℚ} {ρ : ℝ}

theorem exists_peak {n : ℕ} (hx : ρ ∈ Icc (l:ℝ) (h:ℝ)) (ht : bisect check n l h = true) :
    ∃ a b : ℚ, ρ ∈ Icc (a:ℝ) (b:ℝ) ∧ check a b = true := by
  induction n generalizing l h with
  | zero => exact ⟨l,h,hx,ht⟩
  | succ n ih =>
    rw [bisect] at ht
    split at ht
    · exact ⟨l,h,hx,by assumption⟩
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ht
    rcases le_total ρ (((l+h)/2:ℚ):ℝ) with hu | hu
    · exact ih ⟨hx.1,hu⟩ hl
    · exact ih ⟨hu,hx.2⟩ hr

theorem peaks_cover (hx : ρ ∈ Icc (l:ℝ) (14/5)) (ht : peaks check l = true) :
    ∃ a b : ℚ, ρ ∈ Icc (a:ℝ) (b:ℝ) ∧ check a b = true := by
  have hu : ρ ≤ ((14/5:ℚ):ℝ) := by push_cast; exact hx.2
  rcases Bool.or_eq_true_iff.mp ht with h | h
  · exact ⟨l,14/5,⟨hx.1,hu⟩,h⟩
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  rcases le_total ρ ((139/100:ℚ):ℝ) with ha | ha
  · exact exists_peak ⟨hx.1,ha⟩ h₂
  · exact ⟨139/100,14/5,⟨ha,hu⟩,(Bool.and_eq_true_iff.mp h₁).2⟩

end Four

end Segments
