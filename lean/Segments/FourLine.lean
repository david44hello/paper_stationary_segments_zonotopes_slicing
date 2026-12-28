-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Peak
public import Segments.Ends
public import Segments.BoxCast
public import Segments.CapMoments

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false

-- Section 9, rational line and loss bounds on a peak interval.
namespace FourLine

open Set Chord Chord.Stats Primary.Ends

/-! All endpoints use the paper's decimal grid. In particular the floor on
the intercept is signed, since the line is formed before the sign test. -/

def down11 (a : ℚ) : ℚ := (⌊10^11 * a⌋ : ℚ) / 10^11
def ceil11 (a : ℚ) : ℚ := (⌈10^11 * a⌉ : ℚ) / 10^11

def δ (ρ₀ : ℚ) : ℚ := min (11 / 40) ((ρ₀ - 2 / 5) / (6 * (3 / 5)))
def B (ρ₀ : ℚ) : ℚ := 2 / 5 + 3 / 5 * δ ρ₀

def mLo (l : ℚ) : ℚ := down11 (Cap.mq 3 l)
def mHi (r : ℚ) : ℚ := ceil11 (Cap.mq 3 r)

/-- The linear coefficient in the error integral is negative. -/
def Ehi (l r ρ₀ : ℚ) : ℚ :=
  let I0 : ℚ := 17593474747593 / 6250000000000
  let I1 : ℚ := -9803312712597 / 10^13
  let I2 : ℚ := 812741225539 / (5 * 10^12)
  let m := mHi r
  let Δ := δ ρ₀
  ceil11 (9 * m * (3 / 5)^3 * Δ^4 *
    (I0 + I1 * (mLo l * Δ) + I2 * (m * Δ)^2))

/-- The variance in the bound on F₃ − F₂ is rounded up at the left endpoint. -/
def Alo (l r : ℚ) : ℚ :=
  (make 3 l r).F3l - 1 - (3 / 5)^2 * Box.Data.ceil10 (Cap.vq 3 l)

def A (l r ρ₀ : ℚ) : ℚ :=
  let p := make 3 l r
  let a := Alo l r - Ehi l r ρ₀
  let ratio := fun v : ℚ => a / (B ρ₀ * (1 + (3 / 5)^2 * v))
  down11 (min (ratio p.vl) (ratio p.vu))

def slope (l r ρ₀ : ℚ) : ℚ := 3 - 1 / B ρ₀ - A l r ρ₀

/-- The lower bound on the quadratic coefficient in (fourfloor). -/
def coeff (l r ρ₀ : ℚ) : ℚ :=
  let p := make 3 l r
  4 / 5 * p.F5l - 4 * (B ρ₀)^2 * (p.F3u + 2 * Ehi l r ρ₀)

def Fraw (l r ρ₀ u₀ u₁ : ℚ) : ℚ :=
  let a := coeff l r ρ₀
  let f := fun u : ℚ => 4 * u * (B ρ₀)^2 + u^2 * a
  min (f u₀) (f u₁)

def F (l r ρ₀ u₀ u₁ : ℚ) : ℚ :=
  min (3 / 2) (max 0 (down11 (Fraw l r ρ₀ u₀ u₁)))

theorem F_bounds (l r ρ₀ u₀ u₁ : ℚ) :
    0 ≤ F l r ρ₀ u₀ u₁ ∧ F l r ρ₀ u₀ u₁ ≤ 3 / 2 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

theorem cast_down11_le (a : ℚ) : (down11 a : ℝ) ≤ (a : ℝ) := by
  apply Rat.cast_le.mpr
  unfold down11
  rw [div_le_iff₀ (by norm_num), mul_comm a]
  exact Int.floor_le _

theorem le_cast_ceil11 (a : ℚ) : (a : ℝ) ≤ (ceil11 a : ℝ) := by
  apply Rat.cast_le.mpr
  unfold ceil11
  rw [le_div_iff₀ (by norm_num), mul_comm a]
  exact Int.le_ceil _

theorem cast_delta (ρ₀ : ℚ) : (δ ρ₀ : ℝ) = Peak.δ ρ₀ := by
  simp only [δ, Peak.δ, Peak.d_eq, Peak.D, Rat.cast_min, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_sub, Rat.cast_mul]

theorem cast_B (ρ₀ : ℚ) : (B ρ₀ : ℝ) = Peak.B ρ₀ := by
  unfold B Peak.B
  push_cast
  rw [cast_delta, Peak.d_eq, Peak.D]

variable {l r ρ₀ u₀ u₁ : ℚ} {c : ℝ}

private theorem cast_unit {a : ℚ} (ha : a ∈ Icc 0 1) : (a : ℝ) ∈ Icc 0 1 :=
  ⟨by exact_mod_cast ha.1, by exact_mod_cast ha.2⟩

theorem m_bounds (hl : l ∈ Icc 0 1) (hr : r ∈ Icc 0 1)
    (hc : c ∈ Ioc 0 1) (hcl : (l : ℝ) ≤ c) (hcr : c ≤ (r : ℝ)) :
    (mLo l : ℝ) ≤ Cap.m 3 c ∧ Cap.m 3 c ≤ (mHi r : ℝ) := by
  have hc' := Ioc_subset_Icc_self hc
  refine ⟨(cast_down11_le _).trans ?_, le_trans ?_ (le_cast_ceil11 _)⟩
  · rw [Cap.cast_mq]
    exact Cap.m_mono 3 (cast_unit hl) hc' hcl
  · rw [Cap.cast_mq]
    exact Cap.m_mono 3 hc' (cast_unit hr) hcr

theorem E_le (hl : l ∈ Icc 0 1) (hr : r ∈ Icc 0 1)
    (hc : c ∈ Ioc 0 1) (hcl : (l : ℝ) ≤ c) (hcr : c ≤ (r : ℝ))
    (hρ : 1 ≤ (ρ₀ : ℝ)) : Peak.E c ρ₀ ≤ (Ehi l r ρ₀ : ℝ) := by
  obtain ⟨hm, hm'⟩ := m_bounds hl hr hc hcl hcr
  refine (Peak.E_le_of_bounds hc hρ hm hm').trans ?_
  unfold Ehi
  dsimp only
  refine le_trans ?_ (le_cast_ceil11 _)
  push_cast
  rw [cast_delta]
  exact le_rfl

private theorem down10_le {a : ℚ} {x : ℝ} (he : (a : ℝ) = x) (hx : 0 ≤ x) :
    (down10 a : ℝ) ≤ x := by
  subst x
  have ha := Rat.cast_nonneg.mp hx
  apply Rat.cast_le.mpr
  unfold down10
  rw [div_le_iff₀ (by norm_num), mul_comm a]
  exact Nat.floor_le (by positivity)

private theorem variance_hi {a : ℚ} (ha : a ∈ Icc 0 1) :
    Cap.v 3 a ≤ (Box.Data.ceil10 (Cap.vq 3 a) : ℝ) :=
  (Cap.cast_vq 3 ha).ge.trans (Rat.cast_le.mpr (Box.Data.le_ceil10 _))

private theorem variance_bounds (hl : l ∈ Icc 0 1) (hr : r ∈ Icc 0 1)
    (hc : c ∈ Ioc 0 1) (hcl : (l : ℝ) ≤ c) (hcr : c ≤ (r : ℝ)) :
    0 ≤ ((make 3 l r).vl : ℝ) ∧ ((make 3 l r).vl : ℝ) ≤ Cap.v 3 c ∧
      Cap.v 3 c ≤ ((make 3 l r).vu : ℝ) := by
  have hc' := Ioc_subset_Icc_self hc
  have hmono := Cap.v_mono (show 0 < 3 by decide)
  have hv : 0 ≤ Cap.v 3 l := (Cap.v_zero 3).ge.trans
    (hmono (left_mem_Icc.mpr zero_le_one) (cast_unit hl) (cast_unit hl).1)
  refine ⟨?_, (down10_le (Cap.cast_vq 3 hl) hv).trans (hmono (cast_unit hl) hc' hcl),
    (hmono hc' (cast_unit hr) hcr).trans (variance_hi hr)⟩
  change 0 ≤ (down10 (Cap.vq 3 l) : ℝ)
  unfold down10
  positivity

private theorem third_left (hl : l ∈ Icc 0 1) (r : ℚ) :
    ((make 3 l r).F3l : ℝ) ≤ Cap.F 3 l Peak.d Peak.D 3 := by
  let D := 6 / ((↑(3 : ℕ) : ℚ) + 7)
  have he : (D : ℝ) = Peak.D := by norm_num [D, Peak.D]
  have hF : (Cap.Fq 3 l (1 - D) D 3 : ℝ) = Cap.F 3 l Peak.d Peak.D 3 := by
    rw [Cap.cast_Fq 3 _ _ _ hl, Rat.cast_sub, Rat.cast_one, he]
    norm_num [Peak.d]
  have hzero : Cap.F 3 0 Peak.d Peak.D 3 = 1 := by
    simp [Cap.F, Cap.expect, Cap.m, Peak.d]
  have hmono := Cap.F_mono (show 0 < 3 by decide)
    (show 0 < Peak.d from sub_pos.mpr Peak.D_lt_one) Peak.D_pos.le 3
  exact down10_le hF (zero_le_one.trans (hzero.ge.trans
    (hmono (left_mem_Icc.mpr zero_le_one) (cast_unit hl) (cast_unit hl).1)))

private theorem second (hc : c ∈ Icc 0 1) :
    Cap.F 3 c Peak.d Peak.D 2 = 1 + Peak.D^2 * Cap.v 3 c := by
  let a := Peak.D^2
  let b := -(2 * Peak.d * Peak.D)
  let k := -(Peak.d^2)
  rw [Cap.F, show (fun x : ℝ => (Peak.d + Peak.D * x)^(2 : ℤ)) =
      (fun x => a * x^2 - b * x - k) by
        funext x
        norm_num [a, b, k]
        ring,
    Cap.expect_sub 3 c (φ := fun x => a * x^2 - b * x) (ψ := fun _ => k)
      (by fun_prop) (by fun_prop),
    Cap.expect_sub 3 c (φ := fun x => a * x^2) (ψ := fun x => b * x)
      (by fun_prop) (by fun_prop),
    Cap.expect_const_mul 3 c a (fun x => x^2), Cap.expect_const_mul 3 c b (fun x => x),
    Cap.expect_sq 3 hc, Cap.expect_id 3 hc, Cap.expect_const 3 hc]
  unfold a b k Peak.d
  ring

theorem Alo_le (hl : l ∈ Icc 0 1) (r : ℚ) (hc : c ∈ Ioc 0 1) (hcl : (l : ℝ) ≤ c) :
    (Alo l r : ℝ) ≤ Cap.F 3 c Peak.d Peak.D 3 - Cap.F 3 c Peak.d Peak.D 2 := by
  have hd : 1 / 3 ≤ Peak.d := by rw [Peak.d_eq]; norm_num
  have hmono := Cap.F3_sub_F2_mono (show 0 < 3 by decide) hd Peak.D_pos.le
  refine le_trans ?_ (hmono (cast_unit hl) (Ioc_subset_Icc_self hc) hcl)
  change (Alo l r : ℝ) ≤ Cap.F 3 l Peak.d Peak.D 3 - Cap.F 3 l Peak.d Peak.D 2
  rw [second (cast_unit hl), sub_add_eq_sub_sub, Alo]
  push_cast
  exact sub_le_sub (sub_le_sub (third_left hl r) le_rfl)
    (mul_le_mul_of_nonneg_left (variance_hi hl) (sq_nonneg _))

/-- Taking both endpoints handles either sign of the numerator. -/
private theorem ratio_min (a : ℝ) {b x y w : ℝ} (hb : 0 < b)
    (hx : 0 ≤ x) (hw : x ≤ w) (hy : w ≤ y) :
    min (a / (b * (1 + x))) (a / (b * (1 + y))) ≤ a / (b * (1 + w)) := by
  have hw' := hx.trans hw
  rcases le_total 0 a with ha | ha
  · refine (min_le_right _ _).trans (div_le_div_of_nonneg_left ha (by positivity) ?_)
    gcongr
  · refine (min_le_left _ _).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonpos_left (by gcongr) ha

theorem A_le (hl : l ∈ Icc 0 1) (hr : r ∈ Icc 0 1)
    (hc : c ∈ Ioc 0 1) (hcl : (l : ℝ) ≤ c) (hcr : c ≤ (r : ℝ))
    (hρ : 1 ≤ (ρ₀ : ℝ)) :
    (A l r ρ₀ : ℝ) ≤
      (Cap.F 3 c Peak.d Peak.D 3 - Cap.F 3 c Peak.d Peak.D 2 - Peak.E c ρ₀) /
        (Peak.B ρ₀ * (1 + Peak.D^2 * Cap.v 3 c)) := by
  obtain ⟨h0, hv, hv'⟩ := variance_bounds hl hr hc hcl hcr
  have hB := Peak.B_pos hρ
  have hz := mul_nonneg (sq_nonneg Peak.D) (h0.trans hv)
  unfold A
  dsimp only
  refine (cast_down11_le _).trans ?_
  rw [Rat.cast_min]
  push_cast
  rw [cast_B]
  refine (ratio_min _ hB (mul_nonneg (sq_nonneg Peak.D) h0)
    (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hv' (sq_nonneg _))).trans ?_
  exact div_le_div_of_nonneg_right
    (sub_le_sub (Alo_le hl r hc hcl) (E_le hl hr hc hcl hcr hρ)) (by positivity)

theorem coeff_le (hl : l ∈ Icc 0 1) (hr : r ∈ Icc 0 1)
    (hc : c ∈ Ioc 0 1) (hcl : (l : ℝ) ≤ c) (hcr : c ≤ (r : ℝ))
    (hρ : 1 ≤ (ρ₀ : ℝ)) :
    (coeff l r ρ₀ : ℝ) ≤ 4 / 5 * Cap.F 3 c Peak.d Peak.D 5 -
      4 * (Peak.B ρ₀)^2 * (Cap.F 3 c Peak.d Peak.D 3 + 2 * Peak.E c ρ₀) := by
  have hp := make_valid (show 2 ≤ 3 by decide) hl hr hc hcl hcr
  have h₅ := hp.fifth_lo
  have h₃ := hp.third_hi
  rw [Peak.high_D] at h₅ h₃
  unfold coeff
  dsimp only
  push_cast
  rw [cast_B]
  exact sub_le_sub (mul_le_mul_of_nonneg_left h₅ (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add h₃
      (mul_le_mul_of_nonneg_left (E_le hl hr hc hcl hcr hρ) (by norm_num))) (by positivity))

/-- Compare the quadratic with its value at the left endpoint. If the
secant slope is negative, the quadratic coefficient is negative, so the
secant slope to the right endpoint is also negative. This includes a
degenerate interval because the proof uses only products. -/
private theorem quad_min (a b : ℝ) {x l r : ℝ} (hl : 0 ≤ l) (hlx : l ≤ x) (hxr : x ≤ r) :
    min (4 * l * b^2 + l^2 * a) (4 * r * b^2 + r^2 * a) ≤ 4 * x * b^2 + x^2 * a := by
  rcases le_or_gt 0 (4 * b^2 + (x + l) * a) with h | h
  · refine (min_le_left _ _).trans ?_
    linarith only [mul_nonneg (sub_nonneg.mpr hlx) h]
  · have ha : a ≤ 0 := by
      by_contra! hpos
      have hx := hl.trans hlx
      exact h.not_ge (by positivity)
    have h' : 4 * b^2 + (x + r) * a ≤ 0 := by
      refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right ?_ ha)) h.le
      exact add_le_add le_rfl (hlx.trans hxr)
    refine (min_le_right _ _).trans ?_
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxr) h']

theorem Fraw_le (hl : l ∈ Icc 0 1) (hr : r ∈ Icc 0 1)
    (hc : c ∈ Ioc 0 1) (hcl : (l : ℝ) ≤ c) (hcr : c ≤ (r : ℝ))
    (hρ : 1 ≤ (ρ₀ : ℝ)) {x : ℝ} (h₀ : 0 ≤ u₀) (hlo : (u₀ : ℝ) ≤ x) (hhi : x ≤ (u₁ : ℝ)) :
    (Fraw l r ρ₀ u₀ u₁ : ℝ) ≤ 4 * x * (Peak.B ρ₀)^2 + x^2 *
      (4 / 5 * Cap.F 3 c Peak.d Peak.D 5 - 4 * (Peak.B ρ₀)^2 *
        (Cap.F 3 c Peak.d Peak.D 3 + 2 * Peak.E c ρ₀)) := by
  unfold Fraw
  dsimp only
  rw [Rat.cast_min]
  push_cast
  rw [cast_B]
  refine (quad_min _ _ (Rat.cast_nonneg.mpr h₀) hlo hhi).trans ?_
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (coeff_le hl hr hc hcl hcr hρ) (sq_nonneg _))

/-- Use the width identity to turn the intercept bound into a line in t. -/
private theorem line_of_A {a b e t u z : ℝ} (hb : 0 < b) (hz : 0 ≤ z)
    (ha : a ≤ e / (b * (1 + z))) (ht : t = 1 - u * (1 + z)) (ht' : t < 1) :
    a + (3 - 1 / b - a) * t ≤ (3 - 1 / b) * t + u * e / b := by
  have hp : 0 < 1 + z := by positivity
  calc
    _ = (3 - 1 / b) * t + (1 - t) * a := by ring
    _ ≤ (3 - 1 / b) * t + (1 - t) * (e / (b * (1 + z))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht'.le))
    _ = _ := by
      rw [ht, sub_sub_cancel]
      congr 1
      field_simp

/-- Section 9. The line and the clipped loss bound hold simultaneously
on a matched chord. Sign checks on the line are left to the rectangle test. -/
theorem sound {Q : Set (Vec 3)} {m w : Vec 3 → ℝ} {b : ℝ}
    (hd : Chord.Data Q m w b) (hb : 0 < b) (hK : Body (band Q m w))
    (hi : cov (band Q m w) = 1)
    (hell : (cov Q - 1).trace = 3 * t Q w - avg Q (fun x => m x^2))
    (H : Cap.Matched Q (residual Q w Peak.D) c)
    (hρ : 1 ≤ (ρ₀ : ℝ)) (hpeak : (ρ₀ : ℝ) ≤ R Q w 0)
    (hl : 0 ≤ l) (hcl : (l : ℝ) ≤ c) (hcr : c ≤ (r : ℝ)) (hr : r ≤ 1)
    (h₀ : 0 ≤ u₀) (hlo : (u₀ : ℝ) ≤ u Q w) (hhi : u Q w ≤ (u₁ : ℝ))
    (_ht : 0 ≤ t Q w) (ht' : t Q w < 1) :
    (A l r ρ₀ : ℝ) + (slope l r ρ₀ : ℝ) * t Q w ≤ (cov Q - 1).trace ∧
    (F l r ρ₀ u₀ u₁ : ℝ) ≤ loss Q m w ∧
    0 ≤ F l r ρ₀ u₀ u₁ ∧ F l r ρ₀ u₀ u₁ ≤ 3 / 2 := by
  have hlr : l ≤ r := Rat.cast_le.mp (hcl.trans hcr)
  have hl' : l ∈ Icc 0 1 := ⟨hl, hlr.trans hr⟩
  have hr' : r ∈ Icc 0 1 := ⟨hl.trans hlr, hr⟩
  refine ⟨?_, ?_, F_bounds _ _ _ _ _⟩
  · have ha := A_le hl' hr' H.param hcl hcr hρ
    rw [← matched_width H Peak.D_pos] at ha
    have hz : 0 ≤ z Q w := average_nonneg hd.body (fun _ _ => sq_nonneg _)
    unfold slope
    push_cast
    rw [cast_B]
    exact (line_of_A (Peak.B_pos hρ) hz ha (t_eq hd hb) ht').trans
      (Peak.fourline hd hb hK hi hell H hρ hpeak)
  · rw [F, Rat.cast_min, Rat.cast_max, Rat.cast_zero]
    refine (min_le_right _ _).trans (max_le (loss_nonneg hd hb) ?_)
    exact (cast_down11_le _).trans ((Fraw_le hl' hr' H.param hcl hcr hρ h₀ hlo hhi).trans
      (Peak.fourfloor hd hb hK hi H hρ hpeak))

end FourLine
end Segments
