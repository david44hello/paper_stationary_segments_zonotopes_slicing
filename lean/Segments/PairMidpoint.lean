-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PairPhi
public import Segments.PairCost

@[expose] public section
noncomputable section
namespace Segments
namespace Pair

set_option autoImplicit false
open Set MeasureTheory Filter Topology

/-! The square estimate, geometric midpoint bound and radial weights of §5. -/

variable {n : ℕ} {e a r s p t u v C x y L b : ℝ} {R m : ℝ → ℝ}

/-- The continuous bound at t=1 also covers a tie. -/
theorem factor_cost (hn : 0 < n) (ht : t ∈ Ioc 0 1)
    (h : |u - v| ≤ C * (1 - t)) :
    u^2 - (1/t)^n * v^2 ≤ C^2 * factor n t := by
  rcases ht.2.eq_or_lt with ht' | ht'
  · subst t
    simp only [sub_self, mul_zero] at h
    simpa [factor] using radial_pair_tie (x := u) (y := v) (p := C) (a := 1) (B := 0)
      one_pos (by simpa using h)
  have hp := ht.1
  have hJ : 1 < (1/t)^n := one_lt_pow₀ (one_lt_div hp |>.mpr ht') hn.ne'
  have hh := radial_pair_cost (x := u) (y := v) (p := C) (a := 1) (B := 0)
    (σ := t) (ρ := 1) zero_le_one hJ (by simpa)
  simp only [zero_add, mul_one, one_mul, one_pow, div_one, one_div, inv_pow, inv_inv] at hh
  rw [one_div, inv_pow]
  refine hh.trans_eq ?_
  rw [← geom_mul]
  unfold factor
  have hg := geom_pos hn hp.le
  have hz := sub_pos.mpr ht'
  field_simp

theorem ratio_cost (hn : 0 < n) (hs : 0 < s) (hsr : s ≤ r) (hr : r ≤ 1)
    (h : |u - v| ≤ C * (1 - s/r)) :
    u^2 - (r/s)^n * v^2 ≤ C^2 * factor n s := by
  have hr' := hs.trans_le hsr
  have ht : s/r ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hs hr', (div_le_one hr').mpr hsr⟩
  have ht' : s ≤ s/r := (le_div_iff₀ hr').mpr (mul_le_of_le_one_right hs.le hr)
  have hcost := factor_cost hn ht h
  rw [one_div, inv_div] at hcost
  exact hcost.trans (mul_le_mul_of_nonneg_left ((factor_strictAntiOn hn).antitoneOn
    ⟨hs.le, hsr.trans hr⟩ ⟨ht.1.le, ht.2⟩ ht') (sq_nonneg _))

/-- Jensen at the inner radius, with parameter r = y/x. -/
theorem chord_at_ratio {F : ℝ → ℝ} (hF : ConcaveOn ℝ (Icc 0 L) F)
    (hx : x ∈ Ioc 0 L) (hr : r ∈ Icc 0 1) (hy : r * x = y) :
    (1 - r) * F 0 + r * F x ≤ F y := by
  have h := hF.2 (left_mem_Icc.mpr (hx.1.le.trans hx.2)) (Ioc_subset_Icc_self hx)
    (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
  simpa [smul_eq_mul, hy] using h

theorem midpoint (hR : ConcaveOn ℝ (Icc 0 L) R)
    (hplus : ConcaveOn ℝ (Icc 0 L) (fun z => p * R z + m z))
    (hminus : ConcaveOn ℝ (Icc 0 L) (fun z => p * R z - m z))
    (hm : m 0 = 0) (hp : 0 < p) (he : 0 < e) (ha : a ∈ Ioo 0 e)
    (hB : b + B n e ≤ R 0) (hx : x ∈ Ioc 0 L) (hr : r ∈ Ioc 0 1) (hy : r * x = y)
    (h₁ : R x = b - a) (h₂ : R y = b + g n e a) :
    ratio n e a ≤ r ∧
    |m x - m y/r| ≤ p * (B n e + a) * (1 - ratio n e a / r) := by
  have hB' := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hr.2)
  have hB'' := mul_le_mul_of_nonneg_left hB' hp.le
  have hr' : 0 < r := hr.1
  have hb := add_pos (B_pos n he) ha.1
  have hσ : ratio n e a * (B n e + a) = B n e - g n e a := div_mul_cancel₀ _ hb.ne'
  have hm' := chord_at_ratio hminus hx (Ioc_subset_Icc_self hr) hy
  have hp' := chord_at_ratio hplus hx (Ioc_subset_Icc_self hr) hy
  have hR' := chord_at_ratio hR hx (Ioc_subset_Icc_self hr) hy
  rw [hm, h₁, h₂] at hm' hp'
  rw [h₁, h₂] at hR'
  constructor
  · exact (div_le_iff₀ hb).mpr (by nlinarith only [hB', hR'])
  · rw [← mul_le_mul_iff_right₀ hr', show r * |m x - m y/r| =
      |r * (m x - m y/r)| by rw [abs_mul, abs_of_pos hr']]
    rw [show r * (m x - m y/r) = r * m x - m y by field_simp,
      show r * (p * (B n e + a) * (1 - ratio n e a / r)) =
        p * (r * (B n e + a) - ratio n e a * (B n e + a)) by field_simp,
      hσ, abs_le]
    constructor <;> nlinarith only [hB'', hm', hp']

theorem normalized_cost (n : ℕ) (he : 0 < e) (ha : a ∈ Icc 0 e) (p : ℝ) :
    a * (p * (B n e + a))^2 * factor n (ratio n e a) = p^2 * e^3 * Phi n (a/e) := by
  rw [Phi, sigma_div n he ha]
  unfold ratio B
  field_simp

theorem weight_identity (hn : 2 ≤ n) (he : 0 < e) (ha : a ∈ Ioo 0 e)
    (hr : 0 < r) (hy : r * x = y) (u v : ℝ) :
    x^(n-2) * (a * u^2) - deriv (g n e) a * (y^(n-2) * (g n e a * v^2)) =
      x^(n-2) * a * (u^2 - (r / ratio n e a)^n * (v/r)^2) := by
  have hpow : r^n = r^(n-2) * r^2 := by rw [← pow_add, Nat.sub_add_cancel hn]
  have ha' := ha.1
  rw [← jacobian n he ha r, hpow, ← hy, mul_pow]
  field_simp

/-- Pointwise estimate with the absolute Jacobian K and both radial weights. -/
theorem weighted_cost (hn : 2 ≤ n) (he : 0 < e) (ha : a ∈ Ioo 0 e)
    (hx : 0 < x) (hr : r ∈ Ioc 0 1) (hy : r * x = y)
    (hsr : ratio n e a ≤ r) (h : |u - v/r| ≤ p * (B n e + a) * (1 - ratio n e a / r))
    {K : ℝ} (hK : deriv (g n e) a ≤ K) :
    x^(n-2) * (a * u^2) - K * (y^(n-2) * (g n e a * v^2)) ≤
      x^(n-2) * (p^2 * e^3 * Phi n (a/e)) := by
  have hy' : 0 < y := hy ▸ mul_pos hr.1 hx
  have hg := (g_mem n he ha).1
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_right hK (by positivity :
    0 ≤ y^(n-2) * (g n e a * v^2))) _).trans ?_
  rw [weight_identity hn he ha hr.1 hy, ← normalized_cost n he (Ioo_subset_Icc_self ha)]
  have hc := ratio_cost (by omega : 0 < n) (ratio_mem_open n he ha).1 hsr hr.2 h
  have hxa := mul_nonneg (pow_nonneg hx.le (n-2)) ha.1.le
  exact (mul_le_mul_of_nonneg_left hc hxa).trans_eq (by ring)

end Pair
end Segments
