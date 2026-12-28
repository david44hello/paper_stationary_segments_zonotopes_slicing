-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FourEigen

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

set_option autoImplicit false

namespace Four
open Spectral Box.Data

variable {C : Mat 3} {u z : ℝ} {r τ u₀ z₀ ρ : ℚ}

def gamma (r τ u₀ : ℚ) :=
  let B := 1/(1-r)
  let Q := B*(τ-B)
  max 0 (min (min 1 (2-τ/Q)) ((1+eta 3)*(2+r-u₀*Q)))

/-- Test the shifted determinant with any admissible supporting parameter.
The second inequality checks the sign needed after substituting the bound on j. -/
def shiftPass (r τ u₀ z₀ : ℚ) : Prop :=
  let B := 1/(1-r)
  let Q := B*(τ-B)
  let γ := gamma r τ u₀
  0 < r ∧ r < 1 ∧ 2*Q ≥ τ ∧ 2*τ ≤ (4-2*γ)*Q ∧
    0 < 6-(4-2*γ)*(2+r-u₀*Q)-γ^2/(1+eta 3)-2*u₀*τ-K 3*z₀

def cornerPass (r τ u₀ ρ : ℚ) : Prop :=
  let B := 1/(1-r)
  let a := 1/ρ
  0 < r ∧ r < 1 ∧ 1 < u₀*a*B*(τ-a-B)

instance : Decidable (shiftPass r τ u₀ z₀) := by unfold shiftPass; infer_instance
instance : Decidable (cornerPass r τ u₀ ρ) := by unfold cornerPass; infer_instance

theorem no_shift (hc : C.PosDef) (hdet : u*C.det ≤ 1)
    (hrev : ((1-C⁻¹)*(1-C⁻¹)).trace + High.η 3 * j C ^ 2 ≤ High.K 3 * z)
    (he : ∀ i, q hc i ≤ r) (ht : (τ:ℝ) ≤ tau C) (hul : (u₀:ℝ) ≤ u) (hz : z ≤ z₀)
    (h : shiftPass r τ u₀ z₀) : False := by
  obtain ⟨hr,hr1,_,hQ,hpass⟩ := h
  let γ := gamma r τ u₀
  have hγ : γ ≤ 1 := max_le zero_le_one ((min_le_left _ _).trans (min_le_left _ _))
  have hh := shift (γ := (γ:ℝ)) hc hdet hrev (by exact_mod_cast hγ)
    (by exact_mod_cast hr : 0 < (r:ℝ)) (by exact_mod_cast hr1) rfl he ht hul hz
    (by exact_mod_cast hQ)
  apply hh.not_gt
  change 0 < 6-(4-2*(γ:ℝ))*(2+r-u₀*(1/(1-r:ℝ)*(τ-1/(1-r:ℝ)))) -
    (γ:ℝ)^2/(1+eta 3)-2*u₀*τ-K 3*(z₀:ℝ)
  unfold eta K ratio at hpass ⊢
  have hpass' := (Rat.cast_lt (K := ℝ)).mpr hpass
  push_cast at hpass'
  exact hpass'

theorem no_corner (hc : C.PosDef) (hdet : u*C.det ≤ 1)
    (he : ∀ i, q hc i ≤ r) (ht : (τ:ℝ) ≤ tau C) (hul : (u₀:ℝ) ≤ u)
    (hu : 0 ≤ u₀) (hρ : 0 < (ρ:ℝ)) (ha : ∀ i, 1/(ρ:ℝ) ≤ 1 + p hc i)
    (h : cornerPass r τ u₀ ρ) : False := by
  obtain ⟨_,hr,hpass⟩ := h
  let B := 1/(1-(r:ℝ))
  let a := 1/(ρ:ℝ)
  have hr' : (r:ℝ) < 1 := by exact_mod_cast hr
  have hB : 0 < B := one_div_pos.mpr (sub_pos.mpr hr')
  have ha' : 0 < a := one_div_pos.mpr hρ
  have hu' : 0 ≤ (u₀:ℝ) := Rat.cast_nonneg.mpr hu
  have hc' := corners (a := a) (B := B) hc (hu'.trans hul) ha'.le
    (fun i => ⟨ha i,eigen_le hc hr' rfl he i⟩)
  have hh : 1 < (u₀:ℝ)*a*B*((τ:ℝ)-a-B) := by unfold a B; exact_mod_cast hpass
  have ht' : 0 ≤ (τ:ℝ)-a-B := by
    by_contra! hbad
    exact (zero_lt_one.trans hh).not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hbad.le)
  refine hh.not_ge ((le_trans ?_ hc').trans hdet)
  have hu₁ := hu'.trans hul
  gcongr

def baseBound (x : ℚ) := min (3/5) (x * Box.Data.up (13/7))

theorem baseBound_le {x : ℝ} {xu : ℚ} (hx : 0 ≤ x) (hx' : x ≤ xu)
    {a : ℝ} (ha : a ≤ 3/5) (hh : |a| ≤ x * Real.sqrt (Box.Data.fourth (↑(3:ℕ):ℝ))) :
    a ≤ (baseBound xu : ℝ) := by
  have h : Real.sqrt (Box.Data.fourth (↑(3:ℕ):ℝ)) ≤ (Box.Data.up (13/7) : ℝ) := by
    have he : Box.Data.fourth (↑(3:ℕ):ℝ) = ((13/7 : ℚ) : ℝ) := by norm_num [Box.Data.fourth]
    rw [he]
    exact sqrt_le_up _
  rw [baseBound,Rat.cast_min,Rat.cast_mul]
  exact le_min (by push_cast; exact ha) ((le_abs_self a).trans (hh.trans
    (mul_le_mul hx' h (Real.sqrt_nonneg _) (hx.trans hx'))))

end Four

end Segments
