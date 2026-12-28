-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.BoxDefs
public import Segments.Traceless

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false
namespace Box

-- Scalar enclosures for the terminal tests.

open Real Traceless

namespace Data

variable {d : Data ℝ} {w : Rounds ℝ} {x y u L T M S : ℝ}

/-- The positive part in Tlo uses the independent sign T ≥ 0. -/
theorem bound_LT (p : d.Encloses x y u) (hβ : 1 ≤ d.β) (he : 0 < d.e)
    (hL : L = d.β * y + u * x * d.e) (hT : T = 2 * (y - u * x)) (ht : 0 ≤ T) :
    0 ≤ d.Llo ∧ d.Llo ≤ L ∧ L ≤ d.Lhi ∧ d.Tlo ≤ T ∧ T ≤ d.Thi := by
  have hβ₀ := zero_le_one.trans hβ
  have hu := p.ulo_nonneg.trans p.ulo_le
  have hx := p.xlo_nonneg.trans p.xlo_le
  have hlo := mul_le_mul p.ulo_le p.xlo_le p.xlo_nonneg hu
  have hhi := mul_le_mul p.le_uhi p.le_xhi hx (hu.trans p.le_uhi)
  refine ⟨add_nonneg (mul_nonneg hβ₀ p.ylo_nonneg)
    (mul_nonneg (mul_nonneg p.ulo_nonneg p.xlo_nonneg) he.le), ?_, ?_, ?_, ?_⟩
  · rw [hL]
    exact add_le_add (mul_le_mul_of_nonneg_left p.ylo_le hβ₀)
      (mul_le_mul_of_nonneg_right hlo he.le)
  · rw [hL]
    exact add_le_add (mul_le_mul_of_nonneg_left p.le_yhi hβ₀)
      (mul_le_mul_of_nonneg_right hhi he.le)
  · rw [hT] at ht ⊢
    exact mul_le_mul_of_nonneg_left
      (max_le (by linarith only [ht]) (sub_le_sub p.ylo_le hhi)) (by norm_num)
  · rw [hT]
    exact mul_le_mul_of_nonneg_left (sub_le_sub p.le_yhi hlo) (by norm_num)

/-- Both scatter bounds have the same monotonicity after treating the
two occurrences of T independently. -/
private theorem scatter_mono {A B J : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (hl : d.Llo ≤ L) (ht : d.Tlo ≤ T) (ht' : T ≤ d.Thi) :
    d.V - J * T^2 - A * (max 0 (L - B * T / A))^2 ≤
    d.V - J * d.Tlo^2 - A * (max 0 (d.Llo - B * d.Thi / A))^2 := by
  have htl : 0 ≤ d.Tlo := mul_nonneg (by norm_num) (le_max_left _ _)
  have hp := sub_le_sub hl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht' hB) hA)
  exact sub_le_sub
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htl ht 2) hJ) _)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl hp) 2) hA)

theorem bound_scatter (hh : 0 < d.h) (hη : 0 ≤ d.η) (hlam : 0 ≤ d.lam)
    (hl : d.Llo ≤ L) (ht : d.Tlo ≤ T) (ht' : T ≤ d.Thi) :
    Mstar d.η d.lam d.V L T ≤ d.Mplus ∧ Sstar d.h d.η d.lam d.V L T ≤ d.Splus := by
  constructor
  · unfold Mstar Mplus
    exact scatter_mono (by positivity) (by positivity) (by positivity) hl ht ht'
  · unfold Sstar Splus
    exact scatter_mono (by positivity) (by positivity) (by positivity) hl ht ht'

theorem bound_inverse (p : d.Encloses x y u) (v : d.Rounded w) (hh : 0 < d.h)
    (hl : d.Llo ≤ L) (hm : M ≤ d.Mplus) :
    Nstar d.h x L M ≤ d.Nplus w.sqrtMK ∧ Nzero d.h x L M ≤ d.NzeroPlus w.sqrtMK := by
  have hx := p.xlo_nonneg.trans p.xlo_le
  have hk := (High.K_pos hh.le).le
  have hη := High.η_nonneg hh.le
  have hs : √(M * High.K d.h) ≤ w.sqrtMK :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hm hk)).trans v.sqrtMK
  have hprod := mul_le_mul p.le_xhi hs (Real.sqrt_nonneg _) (hx.trans p.le_xhi)
  have hd : d.Dstar w.sqrtMK ≤ (max 0 (L - x * √(M * High.K d.h)))^2 :=
    pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub hl hprod)) 2
  exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left hd (add_nonneg hη
    (one_div_nonneg.mpr hh.le))) _, sub_le_sub_left (mul_le_mul_of_nonneg_left hd hη) _⟩

theorem bound_tail (p : d.Encloses x y u) (hxy : d.xhi * d.yhi < 1) :
    y^2 * Traceless.C0 (x * y) ≤ d.tail := by
  have hx := p.xlo_nonneg.trans p.xlo_le
  have hy := p.ylo_nonneg.trans p.ylo_le
  have hp := mul_le_mul p.le_xhi p.le_yhi hy (hx.trans p.le_xhi)
  have hn := mul_nonneg hx hy
  exact mul_le_mul (pow_le_pow_left₀ hy p.le_yhi 2) (C0_mono hn hp hxy)
    (C0_nonneg hn (hp.trans_lt hxy)) (sq_nonneg _)

theorem bound_G (p : d.Encloses x y u) (hx : 0 < x)
    (hβ : 1 ≤ d.β) (he : 0 < d.e) (hxy : d.xhi * d.yhi < 1) :
    d.Gminus ≤ Gstar x y u d.β d.e := by
  have hy := p.ylo_nonneg.trans p.ylo_le
  have hY : d.Y0 ≤ y / x :=
    max_le p.fstar_le (div_le_div₀ hy p.ylo_le hx p.le_xhi)
  rw [Gstar, mul_div_assoc]
  exact sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr hβ))
    (mul_le_mul_of_nonneg_right p.ulo_le he.le)) (bound_tail p hxy)

/-- Normalize the log remainder before substituting the two endpoints.
Only the Hermite branch requires a positive lower endpoint for x. -/
theorem bound_log (p : d.Encloses x y u) (hu : 0 < u) (hu_eq : u = 1 - x * y)
    (hxy : d.xhi * d.yhi < 1) (hlo : 0 < d.xlo) :
    -Real.log u / x^2 ≤ d.yhi / d.xlo + d.tail := by
  have hx := hlo.trans_le p.xlo_le
  have hy := p.ylo_nonneg.trans p.ylo_le
  have hs := log_remainder (mul_nonneg hx.le hy) (show x * y < 1 by linarith only [hu, hu_eq])
  rw [← hu_eq] at hs
  calc
    _ ≤ (x * y + (x * y)^2 * Traceless.C0 (x * y)) / x^2 :=
      div_le_div_of_nonneg_right hs (sq_nonneg _)
    _ = y / x + y^2 * Traceless.C0 (x * y) := by field_simp
    _ ≤ _ := add_le_add (div_le_div₀ (hy.trans p.le_yhi) p.le_yhi hlo p.xlo_le) (bound_tail p hxy)

theorem bound_sufficient (p : d.Encloses x y u) (v : d.Rounded w) (hh : 0 < d.h)
    (hl₀ : 0 ≤ d.Llo) (hl : d.Llo ≤ L) (hl' : L ≤ d.Lhi)
    (hm : M ≤ d.Mplus) (hs : S ≤ d.Splus) (hs₀ : 0 ≤ S)
    (hn : Nstar d.h x L M ≤ d.Nplus w.sqrtMK) (hn₀ : 0 ≤ Nstar d.h x L M) :
    cost d.h x L M S (Nstar d.h x L M) ≤ d.sufficient w := by
  have hsn := (Real.sqrt_le_sqrt (mul_le_mul hs hn hn₀ (hs₀.trans hs))).trans v.sn
  have hnum := add_le_add
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (hl₀.trans hl) hl' 2) hh.le) hsn
  have hx := p.xlo_nonneg
  have hden := div_le_div_of_nonneg_right
    (mul_le_mul p.xlo_le hl hl₀ (hx.trans p.xlo_le)) hh.le
  refine add_le_add (div_le_div_of_nonneg_right hm (by norm_num))
    (div_le_div₀ ?_ hnum ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hden) (by norm_num)))
  · exact (add_nonneg (div_nonneg (sq_nonneg _) hh.le) (Real.sqrt_nonneg _)).trans hnum
  · positivity

theorem bound_invcost (p : d.Encloses x y u) (v : d.Rounded w)
    (hm : M ≤ d.Mplus) (hn : Nzero d.h x L M ≤ d.NzeroPlus w.sqrtMK)
    (hn₀ : 0 ≤ Nzero d.h x L M) :
    Nzero d.h x L M * (1 + x * √M) * (1/2 + x * √M/6) ≤ d.invcost w := by
  have hx := p.xlo_nonneg.trans p.xlo_le
  have hr := mul_le_mul p.le_xhi ((Real.sqrt_le_sqrt hm).trans v.m)
    (Real.sqrt_nonneg _) (hx.trans p.le_xhi)
  have hn' := hn₀.trans hn
  have hr' := (mul_nonneg hx (Real.sqrt_nonneg M)).trans hr
  have hfirst := mul_le_mul hn (add_le_add (le_refl (1 : ℝ)) hr) (by positivity) hn'
  exact mul_le_mul hfirst (add_le_add le_rfl (div_le_div_of_nonneg_right hr (by norm_num)))
    (by positivity) (by positivity)

end Data

end Box
end Segments
