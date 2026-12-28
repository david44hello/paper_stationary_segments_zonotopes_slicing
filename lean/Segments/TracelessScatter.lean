-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Spectral
public import Segments.High

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false
namespace Traceless

-- Completing squares and centering both traces in §6.

open Real

/-- Distance to the half-line starting at L, squared. -/
theorem posPart_sq_le {L l : ℝ} (hl : L ≤ l) (c : ℝ) :
    max 0 (L - c) ^ 2 ≤ (l - c) ^ 2 := by
  have hm : max 0 (L - c) ≤ |l - c| :=
    max_le (abs_nonneg _) ((sub_le_sub_right hl c).trans (le_abs_self _))
  simpa only [sq_abs] using pow_le_pow_left₀ (le_max_left 0 (L - c)) hm 2

/-- A single minimization. The parameter k is zero for the full trace and
1/h when the squared mean is removed from that trace. -/
private theorem scatter_aux {H η T l lam V L k : ℝ}
    (hlam : 0 ≤ lam) (hk : 0 ≤ k) (hl : L ≤ l)
    (hcost : H + η*T^2 + (l-T)^2 + lam*(l-(1+η)*T)^2 ≤ V) :
    let A := 1+lam+k
    let B := 1+lam*(1+η)
    H - k*l^2 ≤ V - (η+(1+η)*k)*B/A*T^2 - A*(max 0 (L-B*T/A))^2 := by
  intro A B
  have hA : 0 < A := by unfold A; positivity
  have hid : (H - k*l^2) + (η+(1+η)*k)*B/A*T^2 + A*(l-B*T/A)^2 =
      H + η*T^2 + (l-T)^2 + lam*(l-(1+η)*T)^2 := by
    field_simp
    unfold A B
    ring
  rw [le_sub_iff_add_le, le_sub_iff_add_le, add_right_comm]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (posPart_sq_le hl _) hA.le)).trans
    (hid.le.trans hcost)

/-- Both minimizations in (scatter). H in this scalar lemma is tr(H²)/z. -/
theorem scatter_bounds {H η T l lam V L h : ℝ} (hh : 0 < h) (hlam : 0 ≤ lam)
    (hl : L ≤ l) (hcost : H + η*T^2 + (l-T)^2 + lam*(l-(1+η)*T)^2 ≤ V) :
    let A := 1+lam+1/h
    let B := 1+lam*(1+η)
    H ≤ V - (η+lam*η^2/(1+lam))*T^2 - (1+lam)*(max 0 (L-B*T/(1+lam)))^2 ∧
    H - l^2/h ≤ V - (η+(1+η)/h)*B/A*T^2 - A*(max 0 (L-B*T/A))^2 := by
  have he : η+lam*η^2/(1+lam) = η*(1+lam*(1+η))/(1+lam) := by
    have hp : 0 < 1+lam := by positivity
    field_simp
    ring
  constructor
  · simpa only [mul_zero, zero_mul, sub_zero, add_zero, he] using
      scatter_aux hlam (le_refl 0) hl hcost
  · simpa only [← div_eq_mul_one_div, mul_comm (1/h) (l^2)] using
      scatter_aux hlam (show 0 ≤ 1/h by positivity) hl hcost

/-- Upper bound M_* on the full forward scatter. -/
def Mstar (η lam V L T : ℝ) : ℝ :=
  let B := 1 + lam*(1+η)
  V - (η + lam*η^2/(1+lam))*T^2 - (1+lam)*(max 0 (L-B*T/(1+lam)))^2

/-- Upper bound S_* on the centered forward scatter. -/
def Sstar (h η lam V L T : ℝ) : ℝ :=
  let A := 1 + lam + 1/h
  let B := 1 + lam*(1+η)
  V - (η+(1+η)/h)*B/A*T^2 - A*(max 0 (L-B*T/A))^2

/-- Upper bound N_* on the centered inverse scatter. -/
def Nstar (h x L M : ℝ) : ℝ :=
  High.K h - (High.η h + 1/h)*(max 0 (L - x*√(M*High.K h)))^2

/-- The corresponding bound N₀ before centering the inverse eigenvalues. -/
def Nzero (h x L M : ℝ) : ℝ :=
  High.K h - High.η h*(max 0 (L - x*√(M*High.K h)))^2

section Scale

variable {H η ell t lam K W z x T V : ℝ}

/-- Divide (cond) by z = x², using Λ = ℓ/x and T = 2t/x. -/
theorem scaled_cost (hx : 0 < x) (hz : z = x^2) (hT : T = 2*t/x)
    (hcond : H + (2*t-ell)^2 + 4*η*t^2 + lam*(ell-2*(1+η)*t)^2 ≤ K*W)
    (hV : K*W/z ≤ V) :
    H/x^2 + η*T^2 + (ell/x-T)^2 + lam*(ell/x-(1+η)*T)^2 ≤ V := by
  subst z T
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right hcond (sq_nonneg x)).trans hV)
  field_simp
  ring

/-- Transfer Cauchy–Schwarz from two actual traces to their bounds divided by z. -/
private theorem scaled_cauchy {a b c M N : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcs : c^2 ≤ a*b) (hM : a/x^2 ≤ M) (hN : b/x^2 ≤ N) :
    c ≤ x^2 * √(M*N) := by
  have hp := (div_nonneg ha (sq_nonneg x)).trans hM
  have hq := (div_nonneg hb (sq_nonneg x)).trans hN
  have hm := (div_le_iff₀ (sq_pos_of_pos hx)).mp hM
  have hn := (div_le_iff₀ (sq_pos_of_pos hx)).mp hN
  have hprod := hcs.trans (mul_le_mul hm hn hb (ha.trans hm))
  refine (le_abs_self c).trans ((sq_le_sq₀ (abs_nonneg c) (by positivity)).mp ?_)
  rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hp hq)]
  exact hprod.trans_eq (by ring)

end Scale

variable {h : ℕ} {C : Mat h}

/-- Traceless part of a matrix. -/
def centered (P : Mat h) : Mat h := P - (P.trace / h) • (1 : Mat h)

/-- Pairing after removing the scalar matrices. -/
theorem trace_centered_mul (hh : 0 < (h : ℝ)) (P Q : Mat h) :
    (centered P * centered Q).trace = (P * Q).trace - P.trace * Q.trace / h := by
  simp only [centered, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul,
    mul_one, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul]
  field_simp
  ring

theorem trace_centered_sq (hh : 0 < (h : ℝ)) (P : Mat h) :
    (centered P * centered P).trace = (P * P).trace - P.trace^2 / h := by
  rw [trace_centered_mul hh, sq]

theorem centered_H_nonneg (hc : C.PosDef) :
    0 ≤ (centered (C-1) * centered (C-1)).trace := by
  unfold centered
  rw [Spectral.trace_shifted_H_sq hc]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem centered_J_nonneg (hc : C.PosDef) :
    0 ≤ (centered (1-C⁻¹) * centered (1-C⁻¹)).trace := by
  unfold centered
  rw [Spectral.trace_shifted_J_sq hc]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Cauchy–Schwarz in the common eigenbasis, after centering. -/
theorem centered_cauchy_sq (hc : C.PosDef) :
    (centered (C-1) * centered (1-C⁻¹)).trace ^ 2 ≤
      (centered (C-1) * centered (C-1)).trace * (centered (1-C⁻¹) * centered (1-C⁻¹)).trace := by
  unfold centered
  rw [Spectral.trace_shifted_HJ hc, Spectral.trace_shifted_H_sq hc, Spectral.trace_shifted_J_sq hc]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Spectral.p hc i - (C-1).trace / h)
    (fun i => Spectral.q hc i - (1-C⁻¹).trace / h)

variable {η T lam V x L M S N : ℝ}

/-- The two matrix estimates of (scatter), with z written as x². -/
theorem scatter_estimates (hh : 0 < (h : ℝ)) (hx : 0 < x) (hlam : 0 ≤ lam)
    (hl : L ≤ (C-1).trace/x)
    (hcost : ((C-1)*(C-1)).trace/x^2 + η*T^2 + ((C-1).trace/x-T)^2 +
      lam*((C-1).trace/x-(1+η)*T)^2 ≤ V) :
    ((C-1)*(C-1)).trace/x^2 ≤ Mstar η lam V L T ∧
    (centered (C-1) * centered (C-1)).trace/x^2 ≤ Sstar h η lam V L T := by
  obtain ⟨hM, hS⟩ := scatter_bounds hh hlam hl hcost
  refine ⟨hM, ?_⟩
  rw [trace_centered_sq hh]
  refine le_trans (le_of_eq ?_) hS
  field_simp

/-- The bound on j/x obtained from the full scatters. -/
theorem j_lower (hc : C.PosDef) (hx : 0 < x) (hl : L ≤ (C-1).trace/x)
    (hM : ((C-1)*(C-1)).trace/x^2 ≤ M)
    (hrev : ((1-C⁻¹)*(1-C⁻¹)).trace + High.η h * (1-C⁻¹).trace^2 ≤ High.K h * x^2) :
    L - x*√(M*High.K h) ≤ (1-C⁻¹).trace/x := by
  have hη := High.η_nonneg (Nat.cast_nonneg h)
  have hJ : ((1-C⁻¹)*(1-C⁻¹)).trace/x^2 ≤ High.K h :=
    (div_le_iff₀ (sq_pos_of_pos hx)).mpr
      ((le_add_of_nonneg_right (mul_nonneg hη (sq_nonneg _))).trans hrev)
  have hp := scaled_cauchy hx (Spectral.trace_H_sq_nonneg hc) (Spectral.trace_J_sq_nonneg hc)
    (Spectral.trace_diff_sq_le hc) hM hJ
  apply (le_div_iff₀ hx).mpr
  linarith only [hp, (le_div_iff₀ hx).mp hl]

/-- Use the positive part of the lower bound for j/x to bound both inverse traces. -/
theorem N_bounds (hh : 0 < (h : ℝ)) (hx : 0 < x)
    (hj : L - x*√(M*High.K h) ≤ (1-C⁻¹).trace/x)
    (hrev : ((1-C⁻¹)*(1-C⁻¹)).trace + High.η h * (1-C⁻¹).trace^2 ≤ High.K h * x^2) :
    ((1-C⁻¹)*(1-C⁻¹)).trace/x^2 ≤ Nzero h x L M ∧
    (centered (1-C⁻¹) * centered (1-C⁻¹)).trace/x^2 ≤ Nstar h x L M := by
  have hη := High.η_nonneg hh.le
  have hd : max 0 (L - x*√(M*High.K h)) ^ 2 ≤ ((1-C⁻¹).trace/x)^2 := by
    simpa only [sub_zero] using posPart_sq_le hj 0
  have hr : ((1-C⁻¹)*(1-C⁻¹)).trace/x^2 + High.η h*((1-C⁻¹).trace/x)^2 ≤ High.K h := by
    rw [div_pow, ← mul_div_assoc, ← add_div]
    exact (div_le_iff₀ (sq_pos_of_pos hx)).mpr hrev
  constructor
  · unfold Nzero
    exact le_sub_iff_add_le.mpr ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hη)).trans hr)
  · rw [trace_centered_sq hh]
    unfold Nstar
    have he : ((1-C⁻¹).trace^2 / h)/x^2 = 1/(h : ℝ)*((1-C⁻¹).trace/x)^2 := by
      field_simp
    rw [sub_div, he]
    have hp := mul_le_mul_of_nonneg_left hd
      (show 0 ≤ High.η h + 1/(h : ℝ) by positivity)
    linarith only [hp, hr]

/-- Pair the two centered parts. The identity tr(HJ) = ℓ - j gives the
factor 1 + ℓ/h on the left. -/
theorem centered_cauchy (hc : C.PosDef) (hh : 0 < (h : ℝ)) (hx : 0 < x)
    (hS : (centered (C-1) * centered (C-1)).trace/x^2 ≤ S)
    (hN : (centered (1-C⁻¹) * centered (1-C⁻¹)).trace/x^2 ≤ N) :
    ((C-1).trace - (1-C⁻¹).trace)*(1 + (C-1).trace/h) ≤
      (C-1).trace^2/h + x^2*√(S*N) := by
  have hp := scaled_cauchy hx (centered_H_nonneg hc) (centered_J_nonneg hc)
    (centered_cauchy_sq hc) hS hN
  rw [trace_centered_mul hh, Spectral.trace_HJ_eq hc] at hp
  linear_combination hp

end Traceless
end Segments
