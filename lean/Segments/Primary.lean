-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Scaled
public import Segments.Radial
public import Segments.TailCost

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

open Real
namespace Chord.Stats

variable {h : ℕ} {Q : Set (Vec h)} {m r : Vec h → ℝ} {b D δ c I B ε a V F : ℝ}

theorem cost_estimate (hd : Data Q m r b) (hb : 0 < b)
    (H : Cap.Matched Q (residual Q r D) c)
    (hD : 0 < D) (hlt : D < 1) (hmin : ∀ x ∈ Q, 1-D ≤ R Q r x)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/3)
    (hpeak : δ ≤ 1 / Cap.P h c / (h+3 : ℝ))
    (hI : (∫ q in Icc 0 1, Pair.Phi (h+1) q) ≤ I)
    (hB : B = 1-D+D*δ)
    (herr : 9*D*δ^4/B * (((h:ℝ)*Cap.m h c)/(3*Cap.v h c)) * I ≤ ε) :
    avg Q (fun x => m x^2) ≤ s Q m r / B + ε*u Q r*z Q r := by
  have hp := Forward.avg_r_pos hb hd
  have hu : 0 < u Q r := by unfold u; positivity
  have hv := Cap.tail_v_pos H.dim H.param
  have hz := matched_width H hD
  have hz' : 0 < z Q r := hz.symm ▸ mul_pos (sq_pos_of_pos hD) hv
  have he (x : Vec h) : (R Q r x - (1-D))/D = residual Q r D x := by
    unfold residual
    field_simp
    ring
  have hpc : δ ≤ ((R Q r 0 - (1-D))/D)/(h+3 : ℝ) := by
    rw [he]
    exact hpeak.trans (div_le_div_of_nonneg_right H.peak (by positivity))
  have hrad := Radial.hrad hd H.dim hb hD hδ hpc hmin
  simp_rw [he, ← hB] at hrad
  have hb' : 0 < B := hB.symm ▸ add_pos (sub_pos.mpr hlt) (mul_pos hD hδ)
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (Cap.tail_m_pos h H.param).le
  have hs := Pair.pairdone (h+1) hD hδ hδ' hb' hv hn
    (show (avg Q r)^2 = 3 * u Q r by unfold u; ring)
    hz hrad (H.pair_htail hδ hδ') hI
  exact hs.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right herr hu.le) hz'.le) _)

theorem clipping {c l r y T : ℝ} (hc : 0 ≤ c) (hl : 0 ≤ l) (hyl : l ≤ y) (hyr : y ≤ r)
    (hT : T ≤ c*l + l^2*B) (hT' : T ≤ c*r + r^2*B) :
    T ≤ c*y + y^2*B := by
  rcases le_total 0 B with h | h
  · exact hT.trans (by gcongr)
  rcases hyl.eq_or_lt with hle | hle
  · rwa [← hle]
  have hr : 0 < r-l := by linarith
  have ht := mul_le_mul_of_nonneg_left hT (sub_nonneg.mpr hyr)
  have ht' := mul_le_mul_of_nonneg_left hT' (sub_nonneg.mpr hyl)
  have hs := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sub_nonneg.mpr hyr) (sub_nonneg.mpr hyl)) h
  apply le_of_mul_le_mul_left _ hr
  linarith only [ht,ht',mul_nonpos_of_nonneg_of_nonpos hr.le hs]

theorem interval_floor {l r' M₅ M₃ Z : ℝ}
    (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hi : cov (band Q m r) = 1) (H : Cap.Matched Q (residual Q r D) c)
    (hD : 0 < D) (hlt : D < 1) (hB : 0 < B) (hB2 : B^2 ≤ 2*(1-D)^2)
    (hε : 0 ≤ ε) (hM : avg Q (fun x => m x^2) ≤ s Q m r/B + ε*u Q r*z Q r)
    (hz : z Q r ≤ Z) (h₅ : M₅ ≤ Cap.F h c (1-D) D 5) (h₃ : Cap.F h c (1-D) D 3 ≤ M₃)
    (hl : 0 ≤ l) (hul : l ≤ u Q r) (hur : u Q r ≤ r')
    (hf : F ≤ max 0 (min (4*l*B^2+l^2*(4/5*M₅-4*B^2*M₃-8*B^3*ε*Z))
      (4*r'*B^2+r'^2*(4/5*M₅-4*B^2*M₃-8*B^3*ε*Z)))) :
    F ≤ loss Q m r := by
  apply hf.trans
  apply max_le (loss_nonneg hd hb)
  apply le_trans _ (loss_floor hd hb hK hi H hD hlt hB hB2 hM)
  let K := 4/5*M₅-4*B^2*M₃-8*B^3*ε*Z
  have h₁ : K ≤ 4/5*Cap.F h c (1-D) D 5-4*B^2*Cap.F h c (1-D) D 3-8*B^3*ε*z Q r := by
    unfold K
    gcongr
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left h₁ (sq_nonneg (u Q r))) _)
  simp only [show ∀ t : ℝ, 4*t*B^2 = 4*B^2*t from fun _ => by ring]
  exact clipping (by positivity) hl hul hur (min_le_left _ _) (min_le_right _ _)

end Chord.Stats
end Segments
