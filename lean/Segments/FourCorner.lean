-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Comparison

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace Four
open Spectral
variable {C : Mat 3} (hc : C.PosDef)

def tau (C : Mat 3) : ℝ := 3 + (C-1).trace
def G (C : Mat 3) : ℝ := (C-1).trace ^ 2 - ((C-1)*(C-1)).trace
def j (C : Mat 3) : ℝ := (1-C⁻¹).trace

include hc

theorem det_J_relation : C.det * (3-j C) = 3+2*(C-1).trace + G C/2 := by
  have h0 := hc.eigenvalues_pos 0
  have h1 := hc.eigenvalues_pos 1
  have h2 := hc.eigenvalues_pos 2
  rw [det_C hc, j, trace_J hc, G, trace_H hc, trace_H_sq hc]
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, q, p, add_sub_cancel]
  field_simp
  ring

theorem trace_det : tau C / C.det =
    3-2*j C + (j C ^ 2-((1-C⁻¹)*(1-C⁻¹)).trace)/2 := by
  have h0 := hc.eigenvalues_pos 0
  have h1 := hc.eigenvalues_pos 1
  have h2 := hc.eigenvalues_pos 2
  rw [tau, trace_H hc, det_C hc, j, trace_J hc, trace_J_sq hc]
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, q, p, add_sub_cancel]
  field_simp
  ring

variable {γ z u r B a τ₀ u₀ z₀ : ℝ}

theorem inverse_tangent
    (hr : ((1-C⁻¹)*(1-C⁻¹)).trace + High.η 3 * j C ^ 2 ≤ High.K 3 * z) :
    6 - (4-2*γ)*j C - γ^2/(1+High.η 3) - 2*(tau C/C.det) - High.K 3*z ≤ 0 := by
  have hp : 0 < 1+High.η 3 := by linarith [High.η_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  have h := div_nonneg (sq_nonneg ((1+High.η 3)*j C - γ)) hp.le
  have haux : 2*γ*j C-γ^2/(1+High.η 3) ≤ (1+High.η 3)*j C^2 := by
    field_simp at h ⊢
    linarith only [h]
  rw [trace_det hc]
  linarith only [hr,haux]

theorem tangent (hu : 0 < u) (hdet : u*C.det ≤ 1)
    (hr : ((1-C⁻¹)*(1-C⁻¹)).trace + High.η 3 * j C ^ 2 ≤ High.K 3 * z)
    (hz : 0 ≤ z) (hγ : γ ≤ 1) :
    u * (6*(1-γ) + (6-4*γ)*(C-1).trace + (2-γ)*G C) ≤
      6*(1-γ) + γ^2/(1+High.η 3)+High.K 3*z := by
  let rhs := 6*(1-γ) + γ^2/(1+High.η 3)+High.K 3*z
  have hk := High.K_pos (by norm_num : (0:ℝ) ≤ 3)
  have hη := High.η_nonneg (by norm_num : (0:ℝ) ≤ 3)
  have hright : 0 ≤ rhs := by unfold rhs; have := sub_nonneg.mpr hγ; positivity
  have hi := mul_le_mul_of_nonneg_left (inverse_tangent (γ := γ) hc hr) hc.det_pos.le
  have hd : C.det * (tau C / C.det) = tau C := mul_div_cancel₀ _ hc.det_pos.ne'
  have hmid : 6*(1-γ)+(6-4*γ)*(C-1).trace+(2-γ)*G C ≤ C.det*rhs := by
    have hg := congrArg (fun t => (4-2*γ)*t) (det_J_relation hc)
    dsimp only [tau,rhs] at hi hd hg ⊢
    linarith only [hi,hd,hg]
  calc
    _ ≤ u*(C.det*rhs) := mul_le_mul_of_nonneg_left hmid hu.le
    _ ≤ rhs := by rw [← mul_assoc]; exact mul_le_of_le_one_left hright hdet

theorem eigen_le (hr : r < 1) (hB : B = 1/(1-r)) (he : ∀ i, q hc i ≤ r) (i : Fin 3) :
    1 + p hc i ≤ B := by
  have h : 1 + p hc i = 1/(1-q hc i) := by rw [one_add_p, one_sub_q, one_div, inv_inv]
  rw [h,hB]
  exact one_div_le_one_div_of_le (sub_pos.mpr hr) (by linarith only [he i])

theorem shifted_det (hb : ∀ i, 1 + p hc i ≤ B) :
    0 ≤ B^3-B^2*tau C+B*C.det*(3-j C)-C.det := by
  have h' := mul_nonneg (mul_nonneg (sub_nonneg.mpr (hb 0)) (sub_nonneg.mpr (hb 1)))
    (sub_nonneg.mpr (hb 2))
  rw [mul_assoc B C.det, det_J_relation hc, G, tau, trace_H hc, trace_H_sq hc, det_C hc]
  simp only [Fin.prod_univ_three, Fin.sum_univ_three]
  linarith only [h']

theorem j_shift (hr : r < 1) (hB : B = 1/(1-r)) (he : ∀ i, q hc i ≤ r) :
    j C ≤ 2+r-B*(tau C-B)/C.det := by
  have hb : 0 < B := hB.symm ▸ one_div_pos.mpr (sub_pos.mpr hr)
  have hs := shifted_det hc (eigen_le hc hr hB he)
  have heq : B*(1-r) = 1 := by rw [hB, div_mul_cancel₀ _ (sub_pos.mpr hr).ne']
  rw [le_sub_comm, div_le_iff₀ hc.det_pos]
  apply le_of_mul_le_mul_left _ hb
  linarith only [hs,congrArg (fun t => t*C.det) heq]

theorem shift (hdet : u*C.det ≤ 1)
    (hrev : ((1-C⁻¹)*(1-C⁻¹)).trace + High.η 3 * j C ^ 2 ≤ High.K 3 * z)
    (hγ : γ ≤ 1) (hr : 0 < r) (hr1 : r < 1) (hB : B = 1/(1-r))
    (he : ∀ i, q hc i ≤ r) (ht : τ₀ ≤ tau C) (hul : u₀ ≤ u) (hz : z ≤ z₀)
    (hQ : 2*τ₀ ≤ (4-2*γ)*(B*(τ₀-B))) :
    6-(4-2*γ)*(2+r-u₀*(B*(τ₀-B)))-γ^2/(1+High.η 3)-2*u₀*τ₀-High.K 3*z₀ ≤ 0 := by
  have hb : 1 ≤ B := by rw [hB, le_div_iff₀ (sub_pos.mpr hr1)]; linarith
  have hfac : 0 ≤ (4-2*γ)*B-2 := by nlinarith
  have hcoef : (4-2*γ)*(B*(τ₀-B))-2*τ₀ ≤ (4-2*γ)*(B*(tau C-B))-2*tau C := by
    linarith only [mul_le_mul_of_nonneg_left ht hfac]
  have hupper : u₀ ≤ 1/C.det := hul.trans ((le_div_iff₀ hc.det_pos).mpr hdet)
  have hstep := (mul_le_mul_of_nonneg_right hupper (sub_nonneg.mpr hQ)).trans
    (mul_le_mul_of_nonneg_left hcoef (one_div_pos.mpr hc.det_pos).le)
  have hj := mul_le_mul_of_nonneg_left (j_shift hc hr1 hB he) (show 0 ≤ 4-2*γ by linarith)
  have hi := inverse_tangent (γ := γ) hc hrev
  simp only [div_eq_mul_inv] at hi hj hstep ⊢
  linarith only [hi,hj,hstep,mul_le_mul_of_nonneg_left hz (High.K_pos (by norm_num : (0:ℝ) ≤ 3)).le]

omit hc in
private theorem corner_aux {x y z : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ Icc a B) (hy : y ∈ Icc a B) (hz : z ∈ Icc a B) :
    a*B*(x+y+z-a-B) ≤ x*y*z := by
  rcases (hx.1.trans hx.2).eq_or_lt with he | h
  · obtain rfl := he
    rw [le_antisymm hx.2 hx.1, le_antisymm hy.2 hy.1, le_antisymm hz.2 hz.1]
    exact le_of_eq (by ring)
  have ht := mul_nonneg (ha.trans h.le)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hy.1)) (sub_nonneg.mpr hz.1))
  have hb := mul_nonneg ha
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)) (sub_nonneg.mpr hz.2))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith only [ht,hb]

theorem corners (hu : 0 ≤ u) (ha : 0 ≤ a) (hs : ∀ i, 1+p hc i ∈ Icc a B) :
    u*a*B*(tau C-a-B) ≤ u*C.det := by
  have hb := mul_le_mul_of_nonneg_left (corner_aux ha (hs 0) (hs 1) (hs 2)) hu
  rw [tau, trace_H hc, det_C hc]
  simp only [Fin.prod_univ_three, Fin.sum_univ_three]
  linarith only [hb]

end Four
end Segments
