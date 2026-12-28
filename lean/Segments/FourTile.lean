-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FromReplay
public import Segments.Peak

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

set_option autoImplicit false

namespace Four
open Chord Chord.Stats Subdivision Primary

/-- The outer rectangle keeps its original y endpoints for the extra tests. -/
def ends (p : Rect) := Ends.make 3 p.a p.b
def zl (p : Rect) := (3/5:ℚ)^2 * (ends p).vl
def zu (p : Rect) := (3/5:ℚ)^2 * (ends p).vu
def tl (p : Rect) := max 0 ((ends p).xl * p.l * (1+zl p) - zu p)
def tu (p : Rect) := min 1 ((ends p).xu * p.m * (1+zu p) - zl p)
def ul (p : Rect) := (1-tu p)/(1+zu p)
def uu (p : Rect) := (1-tl p)/(1+zl p)
def pl (p : Rect) := 2/5 + 3/5*(ends p).peak

structure Limits (p : Rect) (x t z u ρ W : ℝ) : Prop where
  xhi : x ≤ (ends p).xu
  zhi : z ≤ zu p
  tlo : (tl p:ℝ) ≤ t
  thi : t ≤ tu p
  ulo : (ul p:ℝ) ≤ u
  uhi : u ≤ uu p
  unn : 0 ≤ ul p
  peak : ρ ∈ Icc (pl p:ℝ) (14/5)
  whi : W ≤ (ends p).Wu

variable {p : Rect} {c x y t₀ z₀ u₀ : ℝ}

theorem variance_bounds (hc : c ∈ Ioc (0:ℝ) 1)
    (hi : p.Inside c y) (hr : p.Range) (hz : z₀ = Peak.D^2 * Cap.v 3 c) :
    0 ≤ (zl p:ℝ) ∧ (zl p:ℝ) ≤ z₀ ∧ z₀ ≤ zu p := by
  have hab : p.a ≤ p.b := by exact_mod_cast hi.1.1.trans hi.1.2
  have ha : p.a ∈ Icc (0:ℚ) 1 := ⟨hr.1,hab.trans hr.2.1⟩
  have hb : p.b ∈ Icc (0:ℚ) 1 := ⟨hr.1.trans hab,hr.2.1⟩
  have ha' : (p.a:ℝ) ∈ Icc 0 1 := ⟨by exact_mod_cast ha.1, by exact_mod_cast ha.2⟩
  have hb' : (p.b:ℝ) ∈ Icc 0 1 := ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  have hc' : c ∈ Icc 0 1 := Ioc_subset_Icc_self hc
  have hv : 0 ≤ Cap.v 3 p.a := (Cap.v_zero 3).symm.le.trans
    (Cap.v_mono (by decide : 0 < 3) (left_mem_Icc.mpr zero_le_one) ha' ha'.1)
  have hv' : 0 ≤ Cap.vq 3 p.a := Rat.cast_nonneg.mp ((Cap.cast_vq 3 ha).symm ▸ hv)
  have hlo : (Ends.down10 (Cap.vq 3 p.a):ℝ) ≤ Cap.v 3 c := by
    refine le_trans ?_ (Cap.v_mono (by decide) ha' hc' hi.1.1)
    rw [← Cap.cast_vq 3 ha]
    apply Rat.cast_le.mpr
    unfold Ends.down10
    rw [div_le_iff₀ (by norm_num),mul_comm (Cap.vq 3 p.a)]
    exact Nat.floor_le (by positivity)
  have hhi := (Cap.v_mono (by decide : 0 < 3) hc' hb' hi.1.2).trans
    ((Cap.cast_vq 3 hb).symm.le.trans (Rat.cast_le.mpr (Box.Data.le_ceil10 _)))
  simp only [zl,zu,ends,Ends.make,hz,Peak.D,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,
    Rat.cast_ofNat]
  refine ⟨?_,mul_le_mul_of_nonneg_left hlo (sq_nonneg _),
    mul_le_mul_of_nonneg_left hhi (sq_nonneg _)⟩
  unfold Ends.down10
  positivity

theorem t_bounds (hi : p.Inside c y) (hr : p.Range)
    (hxlo : 0 ≤ ((ends p).xl:ℝ)) (hxl : ((ends p).xl:ℝ) ≤ x)
    (hxu : x ≤ (ends p).xu) (hv : 0 ≤ (zl p:ℝ) ∧ (zl p:ℝ) ≤ z₀ ∧ z₀ ≤ zu p)
    (ht : t₀ = 1-u₀*(1+z₀)) (hu : u₀ = 1-x*y) (ht₀ : 0 ≤ t₀) (ht₁ : t₀ ≤ 1) :
    (tl p:ℝ) ≤ t₀ ∧ t₀ ≤ tu p := by
  have hyl : 0 ≤ (p.l:ℝ) := Rat.cast_nonneg.mpr hr.2.2.1
  have hx := hxlo.trans hxl
  have hy := hyl.trans hi.2.1
  have he : t₀ = x*y*(1+z₀)-z₀ := by rw [ht,hu]; ring
  have hz := hv.1.trans hv.2.1
  have hl := mul_le_mul hxl hi.2.1 hyl hx
  have hh := mul_le_mul hxu hi.2.2 hy (hx.trans hxu)
  simp only [tl,tu]
  push_cast
  refine ⟨max_le ht₀ ?_, le_min ht₁ ?_⟩
  · rw [he]
    exact sub_le_sub (mul_le_mul hl (add_le_add le_rfl hv.2.1)
      (add_nonneg zero_le_one hv.1) (mul_nonneg hx hy)) hv.2.2
  · rw [he]
    exact sub_le_sub (mul_le_mul hh (add_le_add le_rfl hv.2.2)
      (by positivity) ((mul_nonneg hx hy).trans hh)) hv.2.1

theorem u_bounds (hv : 0 ≤ (zl p:ℝ) ∧ (zl p:ℝ) ≤ z₀ ∧ z₀ ≤ zu p)
    (ht : t₀ = 1-u₀*(1+z₀)) (hu : 0 < u₀)
    (htl : (tl p:ℝ) ≤ t₀) (htu : t₀ ≤ tu p) :
    (ul p:ℝ) ≤ u₀ ∧ u₀ ≤ uu p ∧ 0 ≤ ul p := by
  have hz := hv.1.trans hv.2.1
  have hzp := hz.trans hv.2.2
  have hzl := hv.1
  have hmin : tu p ≤ 1 := min_le_left _ _
  have hul : 0 ≤ ul p := div_nonneg (sub_nonneg.mpr hmin)
    (add_nonneg zero_le_one (Rat.cast_nonneg.mp hzp))
  refine ⟨?_,?_,hul⟩
  · rw [ul,Rat.cast_div,Rat.cast_sub,Rat.cast_add,Rat.cast_one,div_le_iff₀ (by positivity)]
    linarith only [ht,htu,mul_le_mul_of_nonneg_left hv.2.2 hu.le]
  · rw [uu,Rat.cast_div,Rat.cast_sub,Rat.cast_add,Rat.cast_one,le_div_iff₀ (by positivity)]
    linarith only [ht,htl,mul_le_mul_of_nonneg_left hv.2.1 hu.le]

end Four

end Segments
