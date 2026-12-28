-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.ThreeTestDefs
public import Segments.Three

@[expose] public section
noncomputable section
namespace Segments
namespace ThreeTest

set_option autoImplicit false

-- Spectral certification and (threegain).
open Three

/-- The nonnegative gap of the eigenvalues of J = 1 - C⁻¹. -/
def gap (C : Mat 2) : ℝ :=
  Real.sqrt (2*Fstar C - 5/2*(1-C⁻¹).trace^2)

theorem gap_eq {C : Mat 2} (hc : C.PosDef) :
    gap C = |Spectral.q hc 0 - Spectral.q hc 1| := by
  dsimp only [gap, Fstar]
  rw [Spectral.trace_J_sq hc, Spectral.trace_J hc, Fin.sum_univ_two, Fin.sum_univ_two,
    ← Real.sqrt_sq_eq_abs]
  congr 1
  ring

/-- The right side I(j₀,g₀) of (threegain), with D = 2/3. -/
def loss (j g : ℝ) : ℝ :=
  let b := 5*j/8 + g/4
  let h := 5/3 * max (b*(28/5)-5*j/4-2/3) 0
  let p := 5*b*h^2/165
  2*(h^3/165+2*p/5-15*p^2/g^2)

theorem cast_gain (j g : ℚ) : (gain j g : ℝ) = loss j g := by
  dsimp only [gain,loss]
  push_cast
  rfl

/-- The only extra input to the analytic test, on the actual base covariance
and width. Its hypotheses are exactly (threespec). -/
def LossAt (C : Mat 2) (z : ℝ) : Prop :=
  ∀ j g : ℝ, z ≤ 7/80 → 1/5 ≤ j → j ≤ (1-C⁻¹).trace → (1-C⁻¹).trace ≤ 8/25 →
    1/4 ≤ g → g ≤ gap C → Fstar C ≤ 2*z - loss j g

/-- A successful downward search certifies the candidate and both grid bounds. -/
theorem pick_spec (base : ℕ) (ok : ℚ → Bool) (n : ℕ)
    (h : 0 < pick base ok n) :
    (base : ℚ)/100 ≤ pick base ok n ∧ pick base ok n ≤ (↑(base+n) : ℚ)/100 ∧
    ok (pick base ok n) = true := by
  induction n with
  | zero =>
    rw [pick] at h ⊢
    dsimp only at h ⊢
    split at h
    · rename_i he
      simp [he]
    · exact (lt_irrefl _ h).elim
  | succ n ih =>
    rw [pick] at h ⊢
    dsimp only at h ⊢
    split at h
    · rename_i he
      rw [ite_eq_left he]
      refine ⟨?_, le_rfl, he⟩
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) (by norm_num)
    · rename_i he
      rw [ite_eq_right he]
      obtain ⟨hl,hr,hok⟩ := ih h
      refine ⟨hl, hr.trans ?_, hok⟩
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by norm_num)

/-- Monotonicity of the trace test up to 0.28 and its comparison
to F* when L = 2+ℓ, X = 1/P* and T is a lower bound on L. -/
private theorem j_lower {T L X Z j j₀ : ℝ}
    (hT : 2 ≤ T) (hL : T ≤ L) (hX : 0 ≤ X) (hj : j = 2-L*X)
    (hF : 7/4*j^2-2*j+2-2*X ≤ 2*Z) (hj₀ : j₀ ≤ 7/25)
    (htest : 2*Z < 7/4*j₀^2-2*j₀+2-(4-2*j₀)/T) : j₀ < j := by
  have hp : 0 < T := by linarith
  have h₁ : 2*X ≤ (4-2*j)/T := by
    rw [le_div_iff₀ hp]
    linarith only [hj, mul_le_mul_of_nonneg_right hL hX]
  have h₂ : 2/T ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  by_contra! h
  have h₃ : 0 ≤ 2-2/T-7/4*(j+j₀) := by linarith only [h₂,h,hj₀]
  have h₄ := mul_nonneg (sub_nonneg.mpr h) h₃
  simp only [div_eq_mul_inv] at h₁ h₄ htest
  linarith only [h₁,h₄,hF,htest]

private theorem gap_lower {T L X U j g₀ : ℝ}
    (hT : 2 ≤ T) (hL : T ≤ L) (hU : 0 ≤ U) (hX : U ≤ X) (hj : j = 2-L*X)
    (hmin : 2 ≤ U*T^2) (hg : g₀^2 ≤ (U*T)^2 - 4*U) :
    g₀^2 ≤ 2*(7/4*j^2-2*j+2-2*X) - 5/2*j^2 := by
  have hx := hU.trans hX
  have h₁ : 0 ≤ (X+U)*T^2-4 := by
    linarith only [hmin, mul_le_mul_of_nonneg_right hX (sq_nonneg T)]
  have h₂ : (X*T)^2 ≤ (X*L)^2 :=
    pow_le_pow_left₀ (mul_nonneg hx (by linarith only [hT]))
      (mul_le_mul_of_nonneg_left hL hx) _
  rw [hj]
  linarith only [hg,h₂,mul_nonneg (sub_nonneg.mpr hX) h₁]

/-- Derive all three spectral inequalities purely from the det and trace
bounds and the two successful grid comparisons. -/
theorem spectral_bounds {C : Mat 2} {T U Z j g : ℝ} (hc : C.PosDef)
    (hU : 0 ≤ U) (hX : U ≤ 1/C.det) (hT : 2 ≤ T) (hL : T ≤ 2+(C-1).trace)
    (hF : Fstar C ≤ 2*Z) (hj : j ≤ 7/25) (hupp : 2-U*T ≤ 8/25)
    (hmin : 2 ≤ U*T^2) (hg : g^2 ≤ (U*T)^2 - 4*U)
    (htest : 2*Z < 7/4*j^2-2*j+2-(4-2*j)/T) :
    j < (1-C⁻¹).trace ∧ (1-C⁻¹).trace ≤ 8/25 ∧ g ≤ gap C := by
  have he : (1-C⁻¹).trace = 2-(2+(C-1).trace)*(1/C.det) := by
    rw [trace_J_eq hc]
    ring
  have hf : Fstar C = 7/4*(1-C⁻¹).trace^2-2*(1-C⁻¹).trace+2-2*(1/C.det) := by
    rw [Fstar, reverse_eq hc]
    ring
  rw [hf] at hF
  refine ⟨j_lower hT hL (hU.trans hX) he hF hj htest, ?_, ?_⟩
  · have hprod := mul_le_mul hL hX hU (by linarith only [hT,hL])
    linarith only [hprod,he,hupp]
  · unfold gap
    rw [hf]
    exact Real.le_sqrt_of_sq_le (gap_lower hT hL hU hX he hmin hg)


private theorem g_candidate {U T : ℚ}
    (hg : 0 < pick 25 (fun x => decide (x^2 ≤ (U*T)^2 - 4*U)) 25) :
    let g := pick 25 (fun x => decide (x^2 ≤ (U*T)^2 - 4*U)) 25
    1/4 ≤ (g : ℝ) ∧ (g : ℝ)^2 ≤ ((U : ℝ)*T)^2-4*U := by
  obtain ⟨hl,_,hh⟩ := pick_spec 25 _ 25 hg
  have hl' := (Rat.cast_le (K := ℝ)).mpr hl
  have hh' := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true hh)
  push_cast at hl' hh'
  exact ⟨le_trans (by norm_num) hl',hh'⟩

private theorem j_candidate {Z T : ℚ}
    (hj : 0 < pick 20 (fun x => decide (2*Z < jExpr T x)) 8) :
    let j := pick 20 (fun x => decide (2*Z < jExpr T x)) 8
    1/5 ≤ (j : ℝ) ∧ (j : ℝ) ≤ 7/25 ∧
      2*(Z : ℝ) < 7/4*(j : ℝ)^2-2*j+2-(4-2*(j : ℝ))/T := by
  obtain ⟨hl,hr,hh⟩ := pick_spec 20 _ 8 hj
  have hl' := (Rat.cast_le (K := ℝ)).mpr hl
  have hr' := (Rat.cast_le (K := ℝ)).mpr hr
  have hh' := (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true hh)
  unfold jExpr at hh'
  push_cast at hl' hr' hh'
  exact ⟨le_trans (by norm_num) hl',hr'.trans (by norm_num),hh'⟩

/-- Step 3. Both hundredth-grid searches must succeed before (threegain)
can be invoked. The preliminary cutoff on R only skips work. -/
theorem gainTest_false {C : Mat 2} {z : ℝ} {Z U T R : ℚ}
    (hc : C.PosDef) (hLoss : LossAt C z) (hz : z ≤ (Z : ℝ))
    (hu : 0 ≤ (U : ℝ)) (hX : (U : ℝ) ≤ 1/C.det)
    (hT : 2 ≤ (T : ℝ)) (hL : (T : ℝ) ≤ 2+(C-1).trace)
    (hR : (R : ℝ) ≤ Fstar C - 2*z) (hF : Fstar C - 2*z ≤ 0)
    (htest : gainTest Z U T R = true) : False := by
  let g := pick 25 (fun x => decide (x^2 ≤ (U*T)^2 - 4*U)) 25
  let j := pick 20 (fun x => decide (2*Z < jExpr T x)) 8
  simp only [gainTest, Bool.and_eq_true_iff, decide_eq_true_eq] at htest
  obtain ⟨⟨⟨⟨⟨⟨_,hZ⟩,hupp⟩,hmin⟩,hg⟩,hj⟩,hgain⟩ := htest
  obtain ⟨hg₀,hgtest⟩ := g_candidate hg
  obtain ⟨hj₀,hj₁,hjtest⟩ := j_candidate hj
  have hZ' := (Rat.cast_le (K := ℝ)).mpr hZ
  have hupp' := (Rat.cast_le (K := ℝ)).mpr hupp
  push_cast at hZ' hupp'
  have hmin' : 2 ≤ (U : ℝ)*(T : ℝ)^2 := by exact_mod_cast hmin
  have hFZ : Fstar C ≤ 2*(Z : ℝ) := by linarith only [hz,hF]
  obtain ⟨hjl,hju,hgl⟩ := spectral_bounds hc hu hX hT hL hFZ hj₁ hupp' hmin' hgtest hjtest
  have h := hLoss j g (hz.trans hZ') hj₀ hjl.le hju hg₀ hgl
  have hp : 0 < (R : ℝ)+(gain j g : ℝ) := by exact_mod_cast hgain
  rw [cast_gain] at hp
  linarith only [hp,hR,h]

end ThreeTest
end Segments
