-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.CapInterval
public import Segments.TailCostNear

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace Primary

open Chord Chord.Stats Real
variable {h : ℕ} {Q : Set (Vec h)} {m r : Vec h → ℝ} {b c D x y I : ℝ}

private theorem third_bound (hd : Data Q m r b) (hb : 0 < b)
    (H : Cap.Matched Q (residual Q r D) c)
    (hD : 0 < D) (hlt : D < 1) (hz : 0 < z Q r)
    {xu v : ℝ} (hxu : z Q r ≤ xu^2) (hv : v ≤ Cap.F h c (1-D) D 3) :
    max (3-3*D/4) ((v-1)/xu^2) * z Q r ≤ 3*z Q r + w Q r := by
  rw [max_mul_of_nonneg _ _ hz.le, max_le_iff]
  have hw := (H.near_chord hD hlt).2.1
  constructor
  · linarith only [hw]
  · by_cases h : v ≤ 1
    · have hu := mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg xu)) hz.le
      linarith only [hu,hw,mul_le_mul_of_nonneg_right hlt.le hz.le,hz]
    · have hu := div_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sq_nonneg xu)
      have hp := hz.trans_le hxu
      calc
        _ ≤ (v-1)/xu^2 * xu^2 := mul_le_mul_of_nonneg_left hxu hu
        _ = v-1 := div_mul_cancel₀ _ hp.ne'
        _ ≤ _ := by linarith only [hv,matched_cube hd hb H hD hlt]

private theorem inv_bound {k l w₀ : ℝ} (hk : 0 ≤ k) (hd : Data Q m r b) (hb : 0 < b)
    (H : Cap.Matched Q (residual Q r D) c)
    (hD : 0 < D) (hlt : D < 1) (hz : 0 < z Q r)
    (hl : l^2 ≤ z Q r) (hw : Cap.F h c (1-D) D (-1)-1 ≤ w₀) :
    k*W Q r/z Q r ≤ if 0 < l then min (k*(1+3*D/(4*(1-D)))) (k*w₀/l^2)
      else k*(1+3*D/(4*(1-D))) := by
  have h₁ := mul_le_mul_of_nonneg_left (H.near_chord hD hlt).2.2 hk
  rw [← mul_div_assoc] at h₁
  split
  · rename_i hl'
    have hW : 0 ≤ W Q r := Forward.W_nonneg hb hd
    have he := (matched_reciprocal H hD hlt).trans hw
    refine le_min h₁ ?_
    calc
      _ ≤ k*w₀/z Q r := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hk) hz.le
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hk (hW.trans he)) (sq_pos_of_pos hl') hl
  · exact h₁

theorem rate_nonneg (H : Cap.Matched Q (residual Q r D) c) :
    0 ≤ (h:ℝ) * Cap.m h c / (3 * Cap.v h c) :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Cap.tail_m_pos _ H.param).le)
    (mul_nonneg (by norm_num) (Cap.tail_v_pos H.dim H.param).le)

theorem Evidence.of_ends (hd : Data Q m r b) (hb : 0 < b)
    (hn : D = High.D ((h:ℝ)+1)) (hl : ∀ p ∈ Q, 1-D ≤ R Q r p)
    (H : Cap.Matched Q (residual Q r D) c)
    (hx : 0 < x) (hz : z Q r = x^2)
    (hI : (∫ a in Icc 0 1, Pair.Phi (h+1) a) ≤ I)
    {s : Ends ℝ} (he : s.Valid h c) (hδ : 0 < (s.convert (h:ℝ) I).δ)
    (hB2 : (s.convert (h:ℝ) I).B^2 ≤ 2*(1-D)^2) :
    Evidence h Q m r c x y (s.convert (h:ℝ) I) := by
  have hD : 0 < D := by rw [hn, High.D]; positivity
  have hlt : D < 1 := by
    rw [hn, High.D, div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) h]
  have hd₀ := sub_pos.mpr hlt
  have hxe : x = D*√(Cap.v h c) := by
    have hq := matched_width H hD
    rw [hz] at hq
    simpa [sqrt_sq hx.le, sqrt_mul (sq_nonneg D), sqrt_sq hD.le] using congrArg Real.sqrt hq
  have hl₁ : s.xl ≤ x := by rw [hxe, hn]; exact he.xl_le
  have hu₁ : x ≤ s.xu := by rw [hxe, hn]; exact he.xu_ge
  have hz' := hz.symm ▸ sq_pos_of_pos hx
  have ht : s.F3l ≤ Cap.F h c (1-D) D 3 := by rw [hn]; exact he.third_lo
  have hw : Cap.F h c (1-D) D (-1)-1 ≤ s.Wu := by rw [hn]; exact he.inv_hi
  have hde : 6/((h:ℝ)+7) = D := by rw [hn, High.D]; ring
  let d := s.convert (h:ℝ) I
  have hB : d.B = 1-D+D*d.δ := by simp only [d, Ends.convert, hde]
  have hb₁ : 0 < d.B := hB.symm ▸ add_pos hd₀ (mul_pos hD hδ)
  have hpeak : d.δ ≤ 1/Cap.P h c / ((h:ℝ)+3) :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right he.peak_le (by positivity))
  have hsmall : d.δ ≤ 1/3 := (min_le_left _ _).trans (by norm_num)
  have hI₀ := (setIntegral_nonneg measurableSet_Icc
    (fun _ hx => Pair.Phi_nonneg (Nat.succ_pos h) hx)).trans hI
  have hr := rate_nonneg H
  have hrate := hr.trans he.rate
  have hε : d.ε = 9*D*d.δ^4/d.B * s.r₀ * I := by simp only [d, Ends.convert, hde]
  have hδ₀ : 0 < d.δ := hδ
  refine ⟨rfl,he.xl_nonneg,hl₁,hu₁,?_,?_,hb₁,?_,?_,?_,he.fifth_lo,he.third_hi,?_⟩
  · dsimp only [Ends.convert]; rw [hde]
    exact lt_of_lt_of_le (by linarith : 0 < 3-3*D/4) (le_max_left _ _)
  · dsimp only [Ends.convert]; rw [hde]
    exact third_bound hd hb H hD hlt hz' (hz.trans_le (pow_le_pow_left₀ hx.le hu₁ _)) ht
  · change d.B^2 ≤ 2*(1-High.D ((h:ℝ)+1))^2
    rwa [← hn]
  · change 0 ≤ d.ε
    rw [hε]
    positivity
  · exact cost_estimate hd hb H hD hlt hl hδ₀ hsmall hpeak hI hB
      (by
        rw [hε]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he.rate (by positivity)) hI₀)
  · dsimp only [Ends.convert]
    rw [hde]
    exact inv_bound (High.K_pos (by positivity)).le hd hb H hD hlt hz'
      ((pow_le_pow_left₀ he.xl_nonneg hl₁ _).trans_eq hz.symm) hw

end Primary
end Segments
