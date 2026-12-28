-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.CapInterval

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false

-- Enclose the cap moments on a closed interval.
open Set Cap Box.Data
namespace Primary.Ends

private theorem down10_nonneg (a : ℚ) : 0 ≤ down10 a := by
  unfold down10
  positivity

private theorem cast_down10_le {a : ℚ} {x : ℝ} (e : (a : ℝ) = x) (hx : 0 ≤ x) :
    (down10 a : ℝ) ≤ x := by
  subst x
  have ha := Rat.cast_nonneg.mp hx
  apply Rat.cast_le.mpr
  unfold down10
  rw [div_le_iff₀ (by norm_num), mul_comm a]
  exact Nat.floor_le (by positivity)

private theorem le_cast_ceil10 (a : ℚ) : (a : ℝ) ≤ ceil10 a := by
  apply Rat.cast_le.mpr
  unfold ceil10
  rw [le_div_iff₀ (by norm_num), mul_comm]
  exact Nat.le_ceil _

private theorem sqrt_le_cast_up (a : ℚ) : Real.sqrt a ≤ up a := by
  have ht := Nat.lt_of_floor_lt (a := 10000000000000000 * a)
    (Nat.lt_succ_sqrt' ⌊10000000000000000 * a⌋₊)
  push_cast at ht
  have hs : a ≤ up a ^ 2 := by
    unfold Box.Data.up
    rw [div_pow, le_div_iff₀ (by norm_num)]
    linarith only [ht]
  refine Real.sqrt_le_iff.mpr ⟨?_, by exact_mod_cast hs⟩
  unfold Box.Data.up
  positivity

/-- Removing the extra unit gives the lower square root, including at zero. -/
private theorem lower_sqrt {a : ℚ} (ha : 0 ≤ a) :
    (↑(up a - 1 / 100000000) : ℝ) ∈ Icc 0 (Real.sqrt a) := by
  let b := ⌊10000000000000000 * a⌋₊
  have he : up a - 1 / 100000000 = (Nat.sqrt b : ℚ) / 100000000 := by
    unfold Box.Data.up b
    ring
  rw [he]
  refine ⟨by positivity, Real.le_sqrt_of_sq_le ?_⟩
  have hb : (Nat.sqrt b : ℚ) ^ 2 ≤ 10000000000000000 * a := by
    calc
      _ ≤ (b : ℚ) := by exact_mod_cast Nat.sqrt_le' b
      _ ≤ _ := Nat.floor_le (by positivity)
  rw [← Rat.cast_pow, Rat.cast_le, div_pow, div_le_iff₀ (by norm_num)]
  linarith only [hb]

variable {h : ℕ} {l r : ℚ} {c : ℝ}

/-- A positive rounded variance forces l > 0, where the tail ratio is antitone.
If the variance rounds to zero, even for l > 0, the global bound suffices. -/
private theorem rate_le (hh : 2 ≤ h) (hl : (l : ℝ) ∈ Icc 0 1) (hc : c ∈ Ioc 0 1)
    (hcl : (l : ℝ) ≤ c) {vl : ℚ} (hvl : 0 ≤ vl) (hlo : (vl : ℝ) ≤ v h l) :
    (h : ℝ) * m h c / (3 * v h c) ≤
      (↑(if vl = 0 then 1 else min 1 (ceil10 (h * mq h l / (3 * vl)))) : ℝ) := by
  have hone : (h : ℝ) * m h c / (3 * v h c) ≤ 1 :=
    (div_le_one (mul_pos (by norm_num) (tail_v_pos hh hc))).mpr
      (h_mul_m_le_three_mul_v h hc)
  split_ifs with hz
  · rwa [Rat.cast_one]
  rw [Rat.cast_min, Rat.cast_one]
  refine le_min hone (le_trans ?_ (le_cast_ceil10 _))
  have hp : 0 < (vl : ℝ) := Rat.cast_pos.mpr (lt_of_le_of_ne hvl (Ne.symm hz))
  have hlp : (l : ℝ) ∈ Ioc 0 1 := by
    refine ⟨lt_of_le_of_ne hl.1 ?_, hl.2⟩
    intro he
    rw [← he, v_zero] at hlo
    exact hp.not_ge hlo
  have hratio : m h c / v h c ≤ m h l / vl :=
    (antitoneOn_m_div_v hh hlp hc hcl).trans
      (div_le_div_of_nonneg_left (m_nonneg h hl) hp hlo)
  rw [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, cast_mq, Rat.cast_mul, Rat.cast_ofNat,
    ← div_mul_div_comm, ← div_mul_div_comm]
  exact mul_le_mul_of_nonneg_left hratio (by positivity)

/-- Section 6, rational verification. The interval may include zero even
though the matched cap parameter c is strictly positive. -/
theorem make_valid (hh : 2 ≤ h) (hl : l ∈ Icc (0 : ℚ) 1) (hr : r ∈ Icc (0 : ℚ) 1)
    (hc : c ∈ Ioc (0 : ℝ) 1) (hcl : (l : ℝ) ≤ c) (hcr : c ≤ (r : ℝ)) :
    Valid (make h l r).toReal h c := by
  have hpos : 0 < h := by omega
  have hl' : (l : ℝ) ∈ Icc 0 1 := ⟨by exact_mod_cast hl.1, by exact_mod_cast hl.2⟩
  have hr' : (r : ℝ) ∈ Icc 0 1 := ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩
  have hc' : c ∈ Icc 0 1 := Ioc_subset_Icc_self hc
  have hz : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  let D := 6 / ((h : ℚ) + 7)
  let δ := High.D ((h : ℝ) + 1)
  have hD : (D : ℝ) = δ := by
    unfold D δ High.D
    push_cast
    ring
  have hδ : 0 < δ := by unfold δ High.D; positivity
  have hd : 0 < 1 - δ := by
    unfold δ High.D
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) h]
  have hv : 0 ≤ v h l := (v_zero h).symm.le.trans (v_mono hpos hz hl' hl'.1)
  let vl := down10 (vq h l)
  let vu := ceil10 (vq h r)
  have hlo : (vl : ℝ) ≤ v h l := cast_down10_le (cast_vq h hl) hv
  have hhi : v h c ≤ (vu : ℝ) :=
    (v_mono hpos hc' hr' hcr).trans ((cast_vq h hr).symm.le.trans (le_cast_ceil10 _))
  have hs := lower_sqrt (down10_nonneg (vq h l))
  have hxl : (↑(D * (up vl - 1 / 100000000)) : ℝ) ∈
      Icc 0 (δ * Real.sqrt (v h c)) := by
    rw [Rat.cast_mul, hD]
    exact ⟨mul_nonneg hδ.le hs.1, mul_le_mul_of_nonneg_left
      (hs.2.trans (Real.sqrt_le_sqrt (hlo.trans (v_mono hpos hl' hc' hcl)))) hδ.le⟩
  have hxu : δ * Real.sqrt (v h c) ≤ (↑(D * up vu) : ℝ) := by
    rw [Rat.cast_mul, hD]
    exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hhi).trans (sqrt_le_cast_up vu)) hδ.le
  have hF (q : ℚ) (hq : q ∈ Icc 0 1) (k : ℕ) :
      (Fq h q (1 - D) D k : ℝ) = F h q (1 - δ) δ k := by
    rw [cast_Fq h _ _ _ hq, Rat.cast_sub, Rat.cast_one, hD]
  have low (k : ℕ) : (down10 (Fq h l (1 - D) D k) : ℝ) ≤ F h c (1 - δ) δ k := by
    have hm := F_mono hpos hd hδ.le k
    have hzero : F h 0 (1 - δ) δ k = 1 := by simp [F, expect, m]
    have hnn := zero_le_one.trans (hzero.ge.trans (hm hz hl' hl'.1))
    exact (cast_down10_le (hF l hl k) hnn).trans (hm hl' hc' hcl)
  refine ⟨?_, hxl.1, hxl.2, hxu, rate_le hh hl' hc hcl (down10_nonneg _) hlo,
    low 3, ?_, low 5, ?_⟩
  · have he : (↑(1 / Pq h l : ℚ) : ℝ) = 1 / P h l := by
      rw [Rat.cast_div, Rat.cast_one, cast_Pq]
    exact (cast_down10_le he (one_div_nonneg.mpr (P_pos h hl').le)).trans
      (cut_mono h hl' hc' hcl)
  · exact (F_mono hpos hd hδ.le 3 hc' hr' hcr).trans
      ((hF r hr 3).symm.le.trans (le_cast_ceil10 _))
  · have hw : (W12Rat h (Pq h r) r (1 - D) D : ℝ) = W12 h r (1 - δ) δ := by
      rw [cast_W12Rat_eq_W12 h _ _ (cast_Pq h r), Rat.cast_sub, Rat.cast_one, hD]
    exact (sub_le_sub (F_mono hpos hd hδ.le (-1) hc' hr' hcr) le_rfl).trans
      ((F_neg_one_sub_one_le_W12 h hr' hd hδ).trans (hw.symm.le.trans (le_cast_ceil10 _)))

end Primary.Ends
end Segments
