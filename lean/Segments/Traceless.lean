-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.TracelessScatter

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false
namespace Traceless

-- The determinant test of §6, through (sufficient).

open Real

/-- The polynomial with geometric remainder used to bound -log(1-r). -/
def C0 (r : ℝ) : ℝ :=
  (∑ i ∈ Finset.range 7, r^i / ((i : ℝ)+2)) + r^7/(9*(1-r))

theorem C0_nonneg {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) : 0 ≤ C0 r := by
  unfold C0
  exact add_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (div_nonneg (pow_nonneg hr _) (mul_nonneg (by norm_num) (sub_nonneg.mpr hr'.le)))

theorem C0_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1) : C0 r ≤ C0 s := by
  unfold C0
  apply add_le_add
  · exact Finset.sum_le_sum fun i _ =>
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hr hrs i) (by positivity)
  · exact div_le_div₀ (pow_nonneg (hr.trans hrs) _) (pow_le_pow_left₀ hr hrs 7)
      (by linarith) (by linarith)

/-- Bound the logarithm tail from degree nine onwards by replacing all
denominators there by nine and summing a geometric series. -/
theorem log_remainder {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    -log (1-r) ≤ r + r^2*C0 r := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (show |r| < 1 by rwa [abs_of_nonneg hr])
  have ht := (hasSum_nat_add_iff' 8).mpr hs
  have hg := (hasSum_geometric_of_lt_one hr hr').mul_left (r^9/9)
  have hb := hasSum_le (by
    intro i
    change r^(i+8+1) / (↑(i+8 : ℕ)+1 : ℝ) ≤ r^9/9 * r^i
    rw [Nat.add_assoc, pow_add, div_mul_eq_mul_div, mul_comm (r^9)]
    norm_num
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) i])
    ) ht hg
  refine (sub_le_iff_le_add.mp hb).trans_eq ?_
  norm_num [C0, Finset.sum_range_succ, div_eq_mul_inv, mul_inv]
  ring

/-- The left side G_* of (sufficient). -/
def Gstar (x y u β e : ℝ) : ℝ := (β-1)*y/x + u*e - y^2*C0 (x*y)

/-- The right side of (sufficient), allowing any valid upper bounds M, S and N. -/
def cost (h x L M S N : ℝ) : ℝ := M/6 + (L^2/h + √(S*N))/(3*(1+x*L/h))

variable {x y u β e L T η lam V M S N : ℝ}

/-- The choice L = βy + uxe separates the common logarithmic term xy. -/
theorem Gstar_le (hx : 0 < x) (hy : 0 ≤ y) (hu : 0 < u) (hu_eq : u = 1-x*y)
    (hL : L = β*y + u*x*e) :
    Gstar x y u β e ≤ (x*L + log u)/x^2 := by
  have hr : x*y < 1 := by linarith only [hu, hu_eq]
  have hp := log_remainder (mul_nonneg hx.le hy) hr
  rw [← hu_eq] at hp
  apply (le_div_iff₀ (sq_pos_of_pos hx)).mpr
  rw [hL, Gstar, sub_mul, add_mul, pow_two x, ← mul_assoc, div_mul_cancel₀ _ hx.ne']
  linarith only [hp]

/-- Monotonicity for the substitution ℓ ≥ xL, including the term from the
centered covariance. The difference is a sum of two nonnegative terms. -/
theorem trace_lower_mono {d a b w : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (hab : a ≤ b) (hw : 0 ≤ w) :
    a - (a^2/d + w)/(3*(1+a/d)) ≤ b - (b^2/d + w)/(3*(1+b/d)) := by
  have hb := ha.trans hab
  have hid (v : ℝ) (hv : 0 ≤ v) :
      v - (v^2/d + w)/(3*(1+v/d)) = (2*v + d - (d^2+d*w)/(d+v))/3 := by
    have hp : 0 < d + v := by positivity
    field_simp
    ring
  rw [hid a ha, hid b hb]
  gcongr

variable {h : ℕ} {C : Mat h}

/-- The lower estimate for log det C obtained from the centered pairing. -/
theorem log_det_lower (hc : C.PosDef) (hh : 0 < (h : ℝ)) (hx : 0 < x)
    (hL : 0 ≤ L) (hl : L ≤ (C-1).trace/x)
    (hM : ((C-1)*(C-1)).trace/x^2 ≤ M)
    (hp : ((C-1).trace - (1-C⁻¹).trace)*(1 + (C-1).trace/h) ≤
      (C-1).trace^2/h + x^2*√(S*N)) :
    x*L - x^2*cost h x L M S N ≤ log C.det := by
  have hxl : x*L ≤ (C-1).trace := by rw [mul_comm]; exact (le_div_iff₀ hx).mp hl
  have he := (mul_nonneg hx.le hL).trans hxl
  have hden : 0 < 1 + (C-1).trace/h := by positivity
  have hdiff := (le_div_iff₀ hden).mpr hp
  have hmono := trace_lower_mono hh (mul_nonneg hx.le hL) hxl
    (show 0 ≤ x^2*√(S*N) by positivity)
  calc
    _ = x*L - ((x*L)^2/h + x^2*√(S*N))/(3*(1+x*L/h)) - M*x^2/6 := by
      unfold cost
      ring
    _ ≤ (C-1).trace - ((C-1).trace^2/h + x^2*√(S*N))/(3*(1+(C-1).trace/h)) - M*x^2/6 :=
      sub_le_sub hmono le_rfl
    _ ≤ log C.det := by
      rw [mul_comm 3, ← div_div]
      linarith only [hdiff, (div_le_iff₀ (sq_pos_of_pos hx)).mp hM, Spectral.log_det_ge hc]

/-- Previous estimates needed by the determinant test. The forward parameter η
may be weakened as in (cond). The inverse bound uses the constants in dimension h.
The constructor `Inputs.of_cond` takes the original unscaled inequalities. -/
structure Inputs (C : Mat h) (x y u β e L T η lam V : ℝ) : Prop where
  hh : 0 < (h : ℝ)
  hx : 0 < x
  hy : 0 ≤ y
  hu : 0 < u
  hu_eq : u = 1-x*y
  hβ : 1 ≤ β
  he : 0 < e
  hL : L = β*y + u*x*e
  hl : L ≤ (C-1).trace/x
  hlam : 0 ≤ lam
  hcost : ((C-1)*(C-1)).trace/x^2 + η*T^2 + ((C-1).trace/x-T)^2 +
    lam*((C-1).trace/x-(1+η)*T)^2 ≤ V
  hrev : ((1-C⁻¹)*(1-C⁻¹)).trace + High.η h * (1-C⁻¹).trace^2 ≤ High.K h * x^2

/-- Start with (L), (cond), the first inequality in (reverse), and V ≥ K W / z.
Here K is the forward constant K_n. The second inequality in (reverse) follows
from positive definiteness by `Spectral.log_det_ge`. -/
theorem Inputs.of_cond {z t W K F : ℝ} (hh : 0 < h)
    (hx : 0 < x) (hz : z = x^2) (hy : 0 ≤ y) (hu : 0 < u)
    (hu_eq : u = 1-x*y) (hT : T = 2*t/x)
    (hβ : 1 ≤ β) (he : 0 < e) (hL : L = β*y + u*x*e) (hl : L ≤ (C-1).trace/x)
    (hF : 0 ≤ F) (hden : (1+η)*F < K) (hlam : lam = F/(K-(1+η)*F))
    (hcond : ((C-1)*(C-1)).trace + (2*t-(C-1).trace)^2 + 4*η*t^2 +
      lam*((C-1).trace-2*(1+η)*t)^2 ≤ K*W)
    (hV : K*W/z ≤ V)
    (hrev : ((1-C⁻¹)*(1-C⁻¹)).trace + High.η h * (1-C⁻¹).trace^2 ≤ High.K h * z) :
    Inputs C x y u β e L T η lam V := by
  refine ⟨by exact_mod_cast hh, hx, hy, hu, hu_eq, hβ, he, hL, hl, ?_,
    scaled_cost hx hz hT hcond hV, ?_⟩
  · rw [hlam]
    exact div_nonneg hF (sub_pos.mpr hden).le
  · rwa [← hz]

theorem Inputs.L_nonneg (d : Inputs C x y u β e L T η lam V) : 0 ≤ L := by
  rw [d.hL]
  exact add_nonneg (mul_nonneg (zero_le_one.trans d.hβ) d.hy)
    (mul_nonneg (mul_nonneg d.hu.le d.hx.le) d.he.le)

/-- Scatter information valid even before the sign of the log comparison is known.
Keeping the actual trace bounds as well as their nonnegativity allows further
tests to use the same estimates. -/
structure Bounds (C : Mat h) (x L M S : ℝ) : Prop where
  hM : ((C-1)*(C-1)).trace/x^2 ≤ M
  hS : (centered (C-1) * centered (C-1)).trace/x^2 ≤ S
  hj : L - x*√(M*High.K h) ≤ (1-C⁻¹).trace/x
  hNzero : ((1-C⁻¹)*(1-C⁻¹)).trace/x^2 ≤ Nzero h x L M
  hN : (centered (1-C⁻¹) * centered (1-C⁻¹)).trace/x^2 ≤ Nstar h x L M
  M_nonneg : 0 ≤ M
  S_nonneg : 0 ≤ S
  Nzero_nonneg : 0 ≤ Nzero h x L M
  N_nonneg : 0 ≤ Nstar h x L M
  pairing : ((C-1).trace - (1-C⁻¹).trace)*(1 + (C-1).trace/h) ≤
    (C-1).trace^2/h + x^2*√(S*Nstar h x L M)
  log_lower : x*L - x^2*cost h x L M S (Nstar h x L M) ≤ log C.det

/-- This step works with upper bounds M and S that need not be sharp. -/
theorem bounds_of_scatter (hc : C.PosDef) (hh : 0 < (h : ℝ)) (hx : 0 < x)
    (hL : 0 ≤ L) (hl : L ≤ (C-1).trace/x)
    (hM : ((C-1)*(C-1)).trace/x^2 ≤ M)
    (hS : (centered (C-1) * centered (C-1)).trace/x^2 ≤ S)
    (hrev : ((1-C⁻¹)*(1-C⁻¹)).trace + High.η h * (1-C⁻¹).trace^2 ≤ High.K h * x^2) :
    Bounds C x L M S := by
  have hj := j_lower hc hx hl hM hrev
  obtain ⟨hNzero, hN⟩ := N_bounds hh hx hj hrev
  have hp := centered_cauchy hc hh hx hS hN
  exact ⟨hM, hS, hj, hNzero, hN,
    (div_nonneg (Spectral.trace_H_sq_nonneg hc) (sq_nonneg x)).trans hM,
    (div_nonneg (centered_H_nonneg hc) (sq_nonneg x)).trans hS,
    (div_nonneg (Spectral.trace_J_sq_nonneg hc) (sq_nonneg x)).trans hNzero,
    (div_nonneg (centered_J_nonneg hc) (sq_nonneg x)).trans hN,
    hp, log_det_lower hc hh hx hL hl hM hp⟩

theorem bounds (hc : C.PosDef) (d : Inputs C x y u β e L T η lam V) :
    Bounds C x L (Mstar η lam V L T) (Sstar h η lam V L T) := by
  obtain ⟨hM, hS⟩ := scatter_estimates d.hh d.hx d.hlam d.hl d.hcost
  exact bounds_of_scatter hc d.hh d.hx d.L_nonneg d.hl hM hS d.hrev

/-- Right side of (sufficient) with exactly the bounds from (scatter) and (reverse). -/
def threshold (h x L T η lam V : ℝ) : ℝ :=
  let M := Mstar η lam V L T
  cost h x L M (Sstar h η lam V L T) (Nstar h x L M)

/-- The gap in (sufficient), multiplied by z, bounds the log comparison from below. -/
theorem log_comparison (hc : C.PosDef) (d : Inputs C x y u β e L T η lam V) :
    x^2*(Gstar x y u β e - threshold h x L T η lam V) ≤ log C.det + log u := by
  have hg := (le_div_iff₀ (sq_pos_of_pos d.hx)).mp (Gstar_le d.hx d.hy d.hu d.hu_eq d.hL)
  have hb : x*L - x^2*threshold h x L T η lam V ≤ log C.det := (bounds hc d).log_lower
  linarith only [hg, hb]

/-- Equation (sufficient) implies the desired strict logarithmic comparison. -/
theorem strict_log_of_sufficient (hc : C.PosDef) (d : Inputs C x y u β e L T η lam V)
    (hsuff : threshold h x L T η lam V < Gstar x y u β e) :
    0 < log C.det + log u :=
  (mul_pos (sq_pos_of_pos d.hx) (sub_pos.mpr hsuff)).trans_le (log_comparison hc d)

/-- The multiplicative form used by the determinant reduction. -/
theorem strict_of_sufficient (hc : C.PosDef) (d : Inputs C x y u β e L T η lam V)
    (hsuff : threshold h x L T η lam V < Gstar x y u β e) :
    1 < u*C.det := by
  have hp := strict_log_of_sufficient hc d hsuff
  rw [← Real.log_mul hc.det_pos.ne' d.hu.ne', mul_comm] at hp
  exact (Real.log_pos_iff (mul_nonneg d.hu.le hc.det_pos.le)).mp hp

/-- Data retained at a point which has not passed the strict comparison.
In particular a negative M, S or N is impossible, and the strict inequality
(sufficient) must fail. The middle log bound is useful for inverse tests. -/
structure Necessary (C : Mat h) (x y u β e L M S : ℝ) : Prop extends Bounds C x L M S where
  G_le : Gstar x y u β e ≤ (x*L + log u)/x^2
  deficit_le : (x*L + log u)/x^2 ≤ ((C-1).trace - log C.det)/x^2
  test_le : Gstar x y u β e ≤ cost h x L M S (Nstar h x L M)

theorem necessary_of_log_nonpos (hc : C.PosDef) (d : Inputs C x y u β e L T η lam V)
    (hns : log C.det + log u ≤ 0) :
    Necessary C x y u β e L (Mstar η lam V L T) (Sstar h η lam V L T) := by
  refine ⟨bounds hc d, Gstar_le d.hx d.hy d.hu d.hu_eq d.hL, ?_, ?_⟩
  · apply div_le_div_of_nonneg_right _ (sq_nonneg x)
    linarith only [hns, (le_div_iff₀ d.hx).mp d.hl]
  · exact le_of_not_gt fun hsuff => hns.not_gt (strict_log_of_sufficient hc d hsuff)

theorem necessary_of_det_le (hc : C.PosDef) (d : Inputs C x y u β e L T η lam V)
    (hns : C.det ≤ 1/u) :
    Necessary C x y u β e L (Mstar η lam V L T) (Sstar h η lam V L T) := by
  apply necessary_of_log_nonpos hc d
  have hp := Real.log_le_log hc.det_pos hns
  rw [one_div, Real.log_inv] at hp
  linarith only [hp]

theorem necessary_of_not_strict (hc : C.PosDef) (d : Inputs C x y u β e L T η lam V)
    (hns : ¬ 1 < u*C.det) :
    Necessary C x y u β e L (Mstar η lam V L T) (Sstar h η lam V L T) :=
  necessary_of_det_le hc d ((le_div_iff₀ d.hu).mpr (by rw [mul_comm]; exact le_of_not_gt hns))

end Traceless
end Segments
