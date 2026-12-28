-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FourBasic

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

set_option autoImplicit false
namespace Four
open Chord Chord.Stats Subdivision Primary

variable {Q : Set (Vec 3)} {m r : Vec 3 → ℝ} {b c x y : ℝ} {p : Rect}

def den (F : ℚ) := Box.Data.K 4 - (1 + Box.Data.eta 4)*F

def eigenPass (axis : ℚ → ℚ → ℚ) (p : Rect) (τ ρ : ℚ) : Prop :=
  let r := baseBound (ends p).xu
  let a := min r (axis (zu p) ρ)
  shiftPass r τ (ul p) (zu p) ∨
    (ρ < 2 ∧ (shiftPass a τ (ul p) (zu p) ∨ cornerPass a τ (ul p) ρ))

instance {axis : ℚ → ℚ → ℚ} {τ ρ : ℚ} : Decidable (eigenPass axis p τ ρ) := by
  unfold eigenPass
  infer_instance

def extra (axis : ℚ → ℚ → ℚ) (p : Rect) (ρ A s F : ℚ) : Prop :=
  let e := A+s*tl p
  0 ≤ A ∧ 0 ≤ s ∧ (3*tu p < e ∨
    0 < den F ∧ (tracePass p F ∨ eigenPass axis p (3+e) ρ ∨
    FourPlane.planePass (ends p).Wu (zu p) (tl p) (tu p) (F/den F) A s))

instance {axis : ℚ → ℚ → ℚ} {ρ A s F : ℚ} : Decidable (extra axis p ρ A s F) := by
  unfold extra
  infer_instance

namespace Situation
variable (A : Situation Q m r b c x y)
    (L : Limits p x (t Q r) (z Q r) (u Q r) (R Q r 0) (W Q r))
    {axis : ℚ → ℚ → ℚ} {τ ρ : ℚ}

include A L

theorem eigen_false (hρ : 0 < (ρ:ℝ)) (hpeak : R Q r 0 ≤ ρ)
    (haxis : ∀ i, Spectral.q A.hd.body.cov_posDef i ≤ (axis (zu p) ρ:ℝ))
    (ht : (τ:ℝ) ≤ tau (cov Q)) (h : eigenPass axis p τ ρ) : False := by
  let hc := A.hd.body.cov_posDef
  have hl : ∀ k ∈ Q, 2/5 ≤ R Q r k := by
    have h := A.hl
    rw [D_eq,Peak.D,show (1:ℝ)-3/5=2/5 by norm_num] at h
    exact h
  have hs := spectrum A.hd A.hb A.hK A.hi hl hρ hpeak
  have hh := Box.q_bound (by decide) A.hd.body (measurable_R A.hd) (R_bound A.hd)
    (mean A.hb A.hd) (horizontal A.hd A.hb A.hK A.hi) A.hx.le A.hxz
  have he (i : Fin 3) : Spectral.q hc i ≤ (baseBound (ends p).xu:ℝ) :=
    baseBound_le A.hx.le L.xhi (hs i).2 (hh i)
  have he' (i : Fin 3) :
      Spectral.q hc i ≤ (min (baseBound (ends p).xu) (axis (zu p) ρ):ℚ) := by
    rw [Rat.cast_min]
    exact le_min (he i) (haxis i)
  rcases h with ha | ⟨_,hb | hb⟩
  · exact no_shift hc A.hdet A.rev he ht L.ulo L.zhi ha
  · exact no_shift hc A.hdet A.rev he' ht L.ulo L.zhi hb
  · exact no_corner hc A.hdet he' ht L.ulo L.unn hρ (fun i => (hs i).1) hb

theorem extra_false {a s F : ℚ}
    (hρ : 0 < (ρ:ℝ)) (hpeak : R Q r 0 ≤ ρ)
    (haxis : ∀ i, Spectral.q A.hd.body.cov_posDef i ≤ (axis (zu p) ρ:ℝ))
    (hell : (a:ℝ) + s*t Q r ≤ (cov Q-1).trace)
    (hf : (F:ℝ) ≤ loss Q m r) (hF : 0 ≤ F) (hF' : F ≤ 3/2)
    (h : extra axis p ρ a s F) : False := by
  obtain ⟨_,hs,h⟩ := h
  have he : (↑(a+s*tl p):ℝ) ≤ (cov Q-1).trace := by
    push_cast
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left L.tlo
      (Rat.cast_nonneg.mpr hs))) hell
  rcases h with hb | ⟨hd,ht | ht | ht⟩
  · have hh : (↑(a+s*tl p):ℝ) ≤ 3*tu p := by
      linarith only [he,A.ell,L.thi,average_nonneg A.hd.body (fun k _ => sq_nonneg (m k))]
    exact hb.not_ge (by exact_mod_cast hh)
  · exact A.trace_false L hf hF' ht
  · exact A.eigen_false L hρ hpeak haxis (by
      rw [Rat.cast_add,Rat.cast_ofNat,tau]
      exact add_le_add le_rfl he) ht
  · have hden : (den F:ℝ) = High.K 4-(1+High.η 4)*(F:ℝ) := by
      unfold den Box.Data.eta Box.Data.K Box.Data.ratio
      push_cast
      rfl
    have hden' : 0 < High.K 4-(1+High.η 4)*(F:ℝ) :=
      (Rat.cast_pos.mpr hd).trans_eq hden
    have hn : (↑(3:ℕ):ℝ)+1 = 4 := by norm_num
    have hcond := Forward.conditional_trace (by decide) A.hb A.hd A.hK A.hi A.hp A.ell hf
      (by rw [hn]; exact hden'.ne')
    rw [hn] at hcond
    have hpass := (FourPlane.planePass_cast _ _ _ _ _ _ _).mpr ht
    rw [Rat.cast_div,hden] at hpass
    exact FourPlane.false_of_planePass_matrix A.hd.body.cov_posDef A.hu A.hdet A.rev L.tlo L.thi
      A.hz.le L.zhi (by rw [t_eq A.hd A.hb]; ring) hell
      (div_nonneg (Rat.cast_nonneg.mpr hF) hden'.le) L.whi hcond hpass

end Situation
end Four

end Segments
