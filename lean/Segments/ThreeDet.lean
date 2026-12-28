-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Spectral

@[expose] public section
noncomputable section
namespace Segments
namespace Three

set_option autoImplicit false
open Set MeasureTheory

open Spectral

def K : ℝ := 183/70
def eta : ℝ := 110/219
def rStar : ℝ := 1+2*eta
def lam (F : ℝ) := F / (K - (1+eta)*F)

/-- Lower bound on the determinant from the forward covariance test. -/
def forwardBound (t B W F : ℝ) :=
  1+t+B+B^2+rStar*t^2 + lam F/2*(rStar*t-B)^2 - K*W/2

/-- Lower bound on the excess in the reverse covariance test. -/
def reverseBound (t z u B γ : ℝ) :=
  2*(1-γ)*u*(t+B)+(4*γ-2)*(1-u)-4*γ^2/7-2*z

def halfShift (t z : ℝ) := 27/10*(1-t)*z

variable {C : Mat 2} {t z u B B' W F γ : ℝ}

theorem det_eq (hc : C.PosDef) :
    C.det = 1+(C-1).trace + ((C-1).trace^2-((C-1)*(C-1)).trace)/2 := by
  rw [det_C hc, trace_H hc, trace_H_sq hc, Fin.prod_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  ring

theorem trace_J_eq (hc : C.PosDef) :
    (1-C⁻¹).trace = 2-(2+(C-1).trace)/C.det := by
  rw [trace_J hc, trace_H hc, det_C hc, Fin.prod_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two, q_eq hc, q_eq hc]
  have hp := one_add_p_pos hc 0
  have hq := one_add_p_pos hc 1
  field_simp
  ring

theorem reverse_eq (hc : C.PosDef) :
    let J := 1-C⁻¹
    (J*J).trace + 3/4*J.trace^2 = 7/4*J.trace^2-2*J.trace+2-2/C.det := by
  have hdet : 1/C.det = (1-q hc 0)*(1-q hc 1) := by
    rw [det_C hc, Fin.prod_univ_two, one_sub_q, one_sub_q, one_add_p, one_add_p,
      one_div, mul_inv]
  dsimp only
  rw [trace_J hc, trace_J_sq hc, Fin.sum_univ_two, Fin.sum_univ_two,
    show 2/C.det = 2*(1/C.det) by ring, hdet]
  ring

theorem lam_den (hF : F ≤ 9/10) : 0 < K-(1+eta)*F := by
  unfold K eta
  linarith

theorem lam_bounds (hF : 0 ≤ F) (hu : F ≤ 9/10) :
    0 ≤ lam F ∧ lam F ≤ 3/4 := by
  have hd := lam_den hu
  refine ⟨div_nonneg hF hd.le, (div_le_iff₀ hd).mpr ?_⟩
  unfold K eta
  linarith

theorem lam_small (hF : 0 ≤ F) (hu : F ≤ 9/10) (ht : t < 1/2) :
    lam F*rStar*t < 1 := by
  obtain ⟨hl,hh⟩ := lam_bounds hF hu
  have hr : 0 ≤ rStar := by norm_num [rStar,eta]
  have h := mul_le_mul_of_nonneg_left ht.le (mul_nonneg hl hr)
  unfold rStar eta at h
  unfold rStar eta
  linarith only [h,hh]

theorem forward_mono (hl : 0 ≤ lam F) (hlt : lam F*rStar*t < 1)
    (hB : 0 ≤ B) (hBB : B ≤ B') :
    forwardBound t B W F ≤ forwardBound t B' W F := by
  have h : 0 ≤ 1-lam F*rStar*t+(1+lam F/2)*(B+B') :=
    add_nonneg (sub_nonneg.mpr hlt.le) (mul_nonneg (by positivity) (by linarith))
  unfold forwardBound
  linarith only [mul_nonneg (sub_nonneg.mpr hBB) h]

theorem forward_det (hc : C.PosDef) (ht : t < 1/2) (hf : 0 ≤ F) (hF : F ≤ 9/10)
    (hB : 0 ≤ B) (hell : t+B ≤ (C-1).trace)
    (htrace : ((C-1)*(C-1)).trace + (2*t-(C-1).trace)^2 + 4*eta*t^2 +
      lam F*((C-1).trace-2*(1+eta)*t)^2 ≤ K*W) :
    forwardBound t B W F ≤ C.det := by
  refine le_trans (forward_mono (lam_bounds hf hF).1 (lam_small hf hF ht) hB
    (show B ≤ (C-1).trace - t by linarith only [hell])) ?_
  rw [det_eq hc]
  unfold forwardBound rStar
  linarith only [htrace]

/-- The tangent is valid even for negative γ. -/
theorem reverse_det (hc : C.PosDef) (hdet : u*C.det ≤ 1) (ht : 0 ≤ t)
    (hB : 0 ≤ B) (hell : t+B ≤ (C-1).trace) (hg : γ ≤ 1/2) :
    reverseBound t z u B γ ≤
      ((1-C⁻¹)*(1-C⁻¹)).trace + 3/4*(1-C⁻¹).trace^2 - 2*z := by
  have hu := (le_div_iff₀ hc.det_pos).mpr hdet
  have hg' : 0 ≤ 1-γ := by linarith
  have hcoef : 0 ≤ 2*(1-γ)*(t+B)+(2-4*γ) :=
    add_nonneg (by positivity) (by linarith)
  have ha := mul_le_mul_of_nonneg_left hu hcoef
  have hb := mul_le_mul_of_nonneg_left hell
    (show 0 ≤ 2*(1-γ)*(1/C.det) by have := hc.det_pos; positivity)
  have h := reverse_eq hc
  dsimp only at h
  rw [h]
  calc
    _ ≤ 2*γ*(1-C⁻¹).trace-4*γ^2/7-2*(1-C⁻¹).trace+2-2/C.det-2*z := by
      rw [trace_J_eq hc]
      unfold reverseBound
      linear_combination ha + hb
    _ ≤ _ := by linarith only [sq_nonneg (7*(1-C⁻¹).trace-4*γ)]

/-- The small-t exclusion uses only the coarse trace bound and the half-threshold shift. -/
theorem small_t_positive (hz : 0 < z) (ht : 3/2*(1-t)*z ≤ t) (ht' : t ≤ 3/40)
    (htz : t^2 ≤ 47/20*z) (hu : t = 1-u*(1+z)) :
    0 < reverseBound t z u (halfShift t z) (7*t/4) := by
  have htz' := mul_le_mul_of_nonneg_right ht' hz.le
  have ht0 : 0 ≤ t := by linarith
  have hz' : z ≤ 73/100*t := by linarith
  have ha : t^2*(-1/4+111/50*t) ≤ t^2*(-1/4+7/2*t-7/4*z) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hb : 47/20*z*(-1/4+111/50*t) ≤ t^2*(-1/4+111/50*t) :=
    mul_le_mul_of_nonpos_right htz (by linarith)
  have hc : 7/5-1471/100*t ≤ 27/5*(1-7/4*t)*(1-t)^2+7*t-4-2*z := by
    linarith only [hz', mul_nonneg (sq_nonneg t) (show 0 ≤ 9/2-7/4*t by linarith)]
  have hpos : 0 < z*(47/20*(-1/4+111/50*t)+7/5-1471/100*t) :=
    mul_pos hz (by linarith)
  apply pos_of_mul_pos_left _ (show 0 ≤ 1+z by positivity)
  have heu : u*(1+z) = 1-t := by linarith
  have hex :
      reverseBound t z u (halfShift t z) (7*t/4)*(1+z) =
        t^2*(-1/4+7/2*t-7/4*z) + z*(27/5*(1-7/4*t)*(1-t)^2+7*t-4-2*z) := by
    unfold reverseBound halfShift
    linear_combination (2*(1-7*t/4)*(t+27/10*(1-t)*z)-(7*t-2))*heu
  rw [hex]
  linarith only [ha,hb,mul_le_mul_of_nonneg_left hc hz.le,hpos]

theorem large_t (hz : 0 < z) (ht : 3/2*(1-t)*z ≤ t) (htz : t^2 ≤ 47/20*z)
    (hu : t = 1-u*(1+z))
    (hrev : reverseBound t z u (halfShift t z) (7*t/4) ≤ 0) : 3/40 < t := by
  by_contra! he
  exact (small_t_positive hz ht he htz hu).not_ge hrev

end Three
end Segments
