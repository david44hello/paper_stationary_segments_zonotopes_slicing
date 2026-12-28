-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.ThreePairFull

@[expose] public section
noncomputable section
namespace Segments
namespace ThreePair

set_option autoImplicit false
open Set MeasureTheory

open Chord Chord.Stats Chord.Forward
variable {Q : Set (Vec 2)} {m r : Vec 2 → ℝ} {b c δ : ℝ}

variable {e C : ℝ}

/-- Beyond the matched band use a uniform bound p C for the absolute midpoint. -/
def cost (e C a : ℝ) : ℝ :=
  if a < e then e^3 * Pair.kernel 3 (a/e) else a*C^2

theorem cost_nonneg (he : 0 < e) (C a : ℝ) : 0 ≤ cost e C a := by
  unfold cost
  split
  · exact mul_nonneg (by positivity) (Pair.kernel_nonneg (by decide) _)
  · rename_i h
    exact mul_nonneg (he.le.trans (le_of_not_gt h)) (sq_nonneg _)

theorem cost_zero (he : 0 < e) (C : ℝ) (a : ℝ) (ha : a ≤ 0) : cost e C a = 0 := by
  rw [cost, ite_eq_left (ha.trans_lt he), Pair.kernel_zero _ (div_nonpos_of_nonpos_of_nonneg ha he.le),
    mul_zero]

theorem cost_mono (he : 0 < e) (hC : 5*e ≤ C) : Monotone (cost e C) := by
  intro x y hxy
  unfold cost
  split_ifs with hx hy hy
  · exact mul_le_mul_of_nonneg_left (Pair.kernel_mono (by decide)
      (div_le_div_of_nonneg_right hxy he.le)) (by positivity)
  · calc
      _ ≤ e^3 * ((3:ℝ)+2)^2 := by
        exact mul_le_mul_of_nonneg_left (by simpa using Pair.kernel_le (by decide : 0 < 3) (x/e))
          (by positivity)
      _ = e * (5*e)^2 := by ring
      _ ≤ y * C^2 := mul_le_mul (le_of_not_gt hy) (by gcongr) (by positivity)
        (he.le.trans (le_of_not_gt hy))
  · exact False.elim (hx (hxy.trans_lt hy))
  · exact mul_le_mul_of_nonneg_right hxy (sq_nonneg _)

theorem integral_cost (he : 0 < e) (hsmall : e ≤ 1/6) (hC : 5*e ≤ C) :
    (∫ a in Icc 0 (1/6), cost e C a) ≤
      2.64 * e^4 + C^2 * ((1/6)^2 - e^2)/2 := by
  have hi := cost_mono he hC
  have hm : (∫ a in (0:ℝ)..e, cost e C a) = e^4 * ∫ q in Icc 0 1, Pair.Phi 3 q := by
    have h := intervalIntegral.integral_comp_div (Pair.kernel 3) (a := 0) (b := e) he.ne'
    rw [zero_div, div_self he.ne', smul_eq_mul,
      intervalIntegral.integral_of_le he.le, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at h
    rw [intervalIntegral.integral_of_le he.le, ← integral_Icc_eq_integral_Ioc,
      integral_Icc_eq_integral_Ioo]
    calc
      _ = ∫ a in Ioo 0 e, e^3 * Pair.kernel 3 (a/e) :=
        setIntegral_congr_fun measurableSet_Ioo fun a ha => ite_eq_left ha.2
      _ = _ := by
        rw [← integral_Icc_eq_integral_Ioo, integral_const_mul, h,
          setIntegral_congr_fun measurableSet_Icc (fun q hq => Pair.kernel_eq 3 hq)]
        ring
  have ht : (∫ a in e..(1/6:ℝ), cost e C a) = C^2 * ((1/6)^2 - e^2)/2 := by
    calc
      _ = ∫ a in e..(1/6:ℝ), a*C^2 := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hsmall]
        exact fun a ha => ite_eq_right (not_lt_of_ge ha.1)
      _ = _ := by rw [intervalIntegral.integral_mul_const, integral_id]; ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/6),
    ← intervalIntegral.integral_add_adjacent_intervals (b := e)
      hi.intervalIntegrable hi.intervalIntegrable, hm, ht, mul_comm 2.64]
  gcongr
  exact integral_Phi_le

private theorem ray {L p : ℝ} {F g : ℝ → ℝ}
    (h : Pair.Ray L p F g) (he : 0 < e) (hC : 5*e ≤ C)
    (hp : 1/2 + Pair.B 3 e ≤ F 0)
    (hm : ∀ x ∈ Ioo 0 L, |g x| ≤ p*C) :
    (∫ x in Icc 0 L, x^(2-1) * ((1/2 - F x) * g x^2)) ≤
      p^2 * ∫ x in Icc 0 L, x^(2-1) * cost e C (1/2 - F x) := by
  let A := Pair.band L (1/2) e F
  let T := Pair.tail L (1/2) e F
  let f := A.indicator (Pair.cost 3 p (1/2) e F)
  let t := T.indicator (Pair.signed 3 (1/2) F g)
  have hs := (Pair.isOpen_band h.concave (1/2) e).measurableSet
  have ht := Pair.measurableSet_tail h.concave (1/2) e
  have hA : IntegrableOn f (Ioo 0 L) := (h.integrable_cost (by decide) he _).indicator hs
  have hT : IntegrableOn t (Ioo 0 L) := (h.integrable_signed 3 _).indicator ht
  have hcost : MonotoneOn (fun x => cost e C (1/2 - F x)) (Icc 0 L) := by
    intro x hx y hy hxy
    exact cost_mono he hC (sub_le_sub_left (h.anti hx hy hxy) _)
  have hm' : MonotoneOn (fun x => p^2 * (x^(2-1) * cost e C (1/2 - F x))) (Icc 0 L) := by
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hx.1 hxy _)
      (hcost hx hy hxy) (cost_nonneg he _ _) (pow_nonneg hy.1 _)) (sq_nonneg _)
  have hi := hm'.integrableOn_isCompact (μ := volume) isCompact_Icc
  refine (h.integral_le_with_tail (by decide : 2 ≤ 3) he hp).trans ?_
  have heq : (∫ x in Ioo 0 L, f x + t x) =
      (∫ x in A, x^(3-2) * (p^2*e^3*Pair.Phi 3 ((1/2-F x)/e))) +
        ∫ x in T, Pair.signed 3 (1/2) F g x := by
    have ha : A ⊆ Ioo 0 L := fun _ hx => hx.1
    have hb : T ⊆ Ioo 0 L := fun _ hx => hx.1
    rw [integral_add hA hT]
    unfold f t
    rw [setIntegral_indicator hs, setIntegral_indicator ht,
      inter_eq_self_of_subset_right ha, inter_eq_self_of_subset_right hb]
    exact congrArg (· + _) (setIntegral_congr_fun hs fun _ hx => Pair.cost_on_band 3 p he hx)
  rw [← heq, ← integral_const_mul, integral_Icc_eq_integral_Ioo]
  refine setIntegral_mono_on (hA.add hT) (hi.mono_set Ioo_subset_Icc_self) measurableSet_Ioo ?_
  intro x hx
  have hx' := hx.1
  by_cases htail : x ∈ T
  · have ha : x ∉ A := fun ha => ha.2.2.not_ge htail.2
    simp only [f, t, indicator_of_notMem ha, indicator_of_mem htail, zero_add,
      Pair.signed, cost, ite_eq_right (not_lt_of_ge htail.2)]
    have hw := sq_le_sq.mpr ((hm x hx).trans (le_abs_self _))
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hw (he.le.trans htail.2)) (pow_nonneg hx'.le (3-2))).trans_eq
      (by ring)
  · have hlt : 1/2 - F x < e := lt_of_not_ge fun h' => htail ⟨hx, h'⟩
    simp only [f, t, indicator_of_notMem htail, add_zero]
    by_cases ha : x ∈ A
    · rw [indicator_of_mem ha, Pair.cost, cost, ite_eq_left hlt]
      exact le_of_eq (by ring)
    · rw [indicator_of_notMem ha]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hx'.le _) (cost_nonneg he _ _))

/-- The integrated matched band and the remaining outer range at half height. -/
theorem threeshort (hd : Data Q m r b) (hb : 0 < b)
    (hl : ∀ x ∈ Q, 1/3 ≤ R Q r x) (H : Cap.Matched Q (Stats.residual Q r (2/3)) c)
    (he : 0 < e) (hs : e ≤ 1/6) (hC : 5*e ≤ C)
    (hpeak : 1/2 + 4*e ≤ R Q r 0) (hm : ∀ x ∈ Q, |m x| ≤ avg Q r*C) :
    avg Q (fun x => m x^2) - 2*s Q m r ≤
      243/4 * (2.64 * e^4 + C^2 * ((1/6)^2 - e^2)/2) * (u Q r * z Q r) := by
  let g (x : Vec 2) := cost e C (1/2 - R Q r x)
  have hc := cost_mono he hC
  have hg : IntegrableOn g Q := by
    have hmR : Measurable (R Q r) := hd.measurable_r.div_const _
    refine IntegrableOn.of_bound hd.body.compact.measure_lt_top
      (hc.measurable.comp (measurable_const.sub hmR)).aestronglyMeasurable (cost e C (1/6)) ?_
    filter_upwards [ae_restrict_mem hd.body.compact.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (cost_nonneg he C _)]
    exact hc (by linarith [hl x hx])
  have hr : 1/2 * avg Q (fun x => m x^2) - s Q m r ≤ (avg Q r)^2 * avg Q g := by
    refine Radial.chord_avg_le_of_ray hd (by decide) hg ?_
    intro θ _ L hL hin
    refine ray (Pair.Ray.of_chord hd (avg_r_pos hb hd) hL hin) he hC ?_
      (fun x hx => hm _ (hin x (Ioo_subset_Icc_self hx)))
    simpa only [Pair.B, Nat.cast_ofNat, zero_smul, show (3:ℝ)+1=4 by norm_num] using hpeak
  have ht := H.tail_cost_deficit (g := cost e C) (by norm_num : (0:ℝ) < 2/3)
    (by norm_num : (0:ℝ) < 1/6) (by norm_num) (z_eq H) (cost_nonneg he C) hc (cost_zero he C)
  have hg' : (fun x => cost e C (1/6 - 2/3 * Stats.residual Q r (2/3) x)) = g := by
    funext x
    unfold g Stats.residual
    congr 1
    ring
  rw [hg'] at ht
  have hz := z_pos H
  have hv := hr.trans (mul_le_mul_of_nonneg_left (ht.trans
    (mul_le_mul_of_nonneg_left (integral_cost he hs hC) (by positivity))) (sq_nonneg _))
  unfold u
  norm_num at hv
  linarith only [hv]

end ThreePair
end Segments

