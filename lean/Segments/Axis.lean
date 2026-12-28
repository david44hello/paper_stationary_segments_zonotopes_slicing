-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.AxisChord

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false
namespace Axis

/-! # The dimension-four axis estimate (Lemma 8.1)

The comparison and table bounds are exact real theorems. The two useful
interfaces are `direction` for a scalar test and `eigenvalue` for the shared
`Spectral.q`. Here we also state the estimate directly for the Rayleigh
quotient, for the largest eigenvalue of J, and for the upper corner in §9. -/

open Chord Chord.Stats Matrix
open scoped MatrixOrder

variable {Q : Set Space} {m r : Space → ℝ} {b : ℝ}

/-- Whitening takes a Euclidean unit vector to a linear form with base
second moment one. Its squared norm is the inverse covariance test. -/
theorem whiten {C : Mat 3} (hc : C.PosDef) (θ : Space) (hθ : normSq θ = 1) :
    ∃ v : Space, quad C v = 1 ∧ 1 - normSq v = quad (1-C⁻¹) θ := by
  let S := CFC.sqrt C
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hSS : S*S = C := CFC.sqrt_mul_sqrt_self _ hc.posSemidef.nonneg
  have hu : IsUnit S := isUnit_of_mul_isUnit_left (hSS.symm ▸ hc.isUnit : IsUnit (S*S))
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have ht := (Matrix.isHermitian_iff_isSymm.mp hS.inv.isHermitian).eq
  have pull (B : Mat 3) :
      quad B (S⁻¹ *ᵥ θ) = quad (S⁻¹ * (B * S⁻¹)) θ := by
    rw [quad,quad,← mulVec_mulVec,dotProduct_mulVec θ,← mulVec_transpose,ht,mulVec_mulVec]
  refine ⟨S⁻¹ *ᵥ θ,?_,?_⟩
  · rw [pull,← hSS,mul_nonsing_inv_cancel_right _ _ hd,nonsing_inv_mul _ hd,
      quad,one_mulVec]
    exact hθ
  have hnorm := pull 1
  rw [one_mul,← Matrix.mul_inv_rev,hSS] at hnorm
  change quad 1 (S⁻¹ *ᵥ θ) = _ at hnorm
  rw [quad,one_mulVec] at hnorm
  rw [normSq,hnorm,quad,quad,sub_mulVec,one_mulVec,dotProduct_sub]
  rw [show dotProduct θ θ = 1 from hθ]

/-- All unit directions, in the original coordinates of the matrix J. -/
theorem rayleigh (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hi : cov (band Q m r) = 1) (hl : ∀ x ∈ Q, 1-High.D (3+1) ≤ R Q r x)
    (θ : Space) (hθ : normSq θ = 1) :
    quad (1-(cov Q)⁻¹) θ ≤ r_axis (z Q r) (R Q r 0) := by
  obtain ⟨v,hv,he⟩ := whiten hd.body.cov_posDef θ hθ
  have hl' : ∀ x ∈ Q, d ≤ R Q r x := by norm_num [High.D,d] at hl ⊢; exact hl
  rw [← he]
  exact direction_dot hd hb hl' (horizontal hd hb hK hi) v hv

theorem J_hermitian (hQ : Body Q) : ((1 : Mat 3) - (cov Q)⁻¹).IsHermitian :=
  Matrix.isHermitian_one.sub hQ.cov_posDef.isHermitian.inv

/-- The ordered Hermitian eigenvalue list starts with the largest eigenvalue. -/
def lambdaMax (hQ : Body Q) : ℝ := (J_hermitian hQ).eigenvalues₀ 0

theorem lambdaMax_greatest (hQ : Body Q) :
    IsGreatest (Set.range (J_hermitian hQ).eigenvalues₀) (lambdaMax hQ) := by
  refine ⟨⟨0,rfl⟩,?_⟩
  rintro _ ⟨i,rfl⟩
  exact (J_hermitian hQ).eigenvalues₀_antitone (Fin.zero_le i)

/-- Lemma 8.1, including the finite table and all analytic comparisons. -/
theorem lemma_8_1 (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hi : cov (band Q m r) = 1) (hl : ∀ x ∈ Q, 1-High.D (3+1) ≤ R Q r x) :
    lambdaMax hd.body ≤ r_axis (z Q r) (R Q r 0) := by
  let H := J_hermitian hd.body
  let e : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := Fintype.equivOfCardEq (Fintype.card_fin _)
  let i := e 0
  let v : Space := ⇑(H.eigenvectorBasis i)
  have hv : normSq v = 1 := by
    have hn := real_inner_self_eq_norm_sq (H.eigenvectorBasis i)
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,
      H.eigenvectorBasis.orthonormal.1 i,one_pow] at hn
    exact hn
  have he : H.eigenvalues i = lambdaMax hd.body := by
    change H.eigenvalues₀ (e.symm (e 0)) = H.eigenvalues₀ 0
    rw [e.symm_apply_apply]
  have hx : (1-(cov Q)⁻¹) *ᵥ v = H.eigenvalues i • v := H.mulVec_eigenvectorBasis i
  have h := rayleigh hd hb hK hi hl v hv
  rw [quad,hx,dotProduct_smul,smul_eq_mul,show dotProduct v v = 1 from hv,mul_one,he] at h
  exact h

/-- The rounded upper-corner bound used in the eigenvalue test in §9. -/
theorem eigenvalue_corner (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hi : cov (band Q m r) = 1) (hl : ∀ x ∈ Q, 1-High.D (3+1) ≤ R Q r x)
    {zHi ρHi : ℝ} (hz : z Q r ≤ zHi) (hρ : R Q r 0 ≤ ρHi) (i : Fin 3) :
    Spectral.q hd.body.cov_posDef i ≤ (⌈10^11*r_axis zHi ρHi⌉ : ℝ)/10^11 := by
  apply le_trans ((eigenvalue hd hb hK hi hl i).trans (r_axis_mono hz hρ))
  rw [le_div_iff₀ (by norm_num),mul_comm]
  exact Int.le_ceil _

end Axis
end Segments
