-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
namespace Segments
namespace Chord

variable {h : ℕ} {b : ℝ}

/-- Jacobi's formula at a scalar matrix, with entrywise derivatives.
In the product rule for any other permutation at least one off-diagonal
factor survives, even after deleting the differentiated entry. -/
theorem hasDerivAt_det_scalar {A : ℝ → Mat (h+1)} {D : Mat (h+1)} {c : ℝ}
    (hA : A b = c • (1 : Mat (h+1)))
    (hd : ∀ i j, HasDerivAt (fun t => A t i j) (D i j) b) :
    HasDerivAt (fun t => (A t).det) (c ^ h * D.trace) b := by
  classical
  have hprod (σ : Equiv.Perm (Fin (h+1))) :=
    HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i t => A t (σ i) i) (f' := fun i => D (σ i) i)
      (fun i _ => hd (σ i) i)
  simp_rw [Matrix.det_apply']
  apply (HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ =>
    (hprod σ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ))).congr_deriv
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp [hA, Finset.card_erase_of_mem, Matrix.trace, Finset.mul_sum]
  · intro σ _ hσ
    have moved : ∃ k, σ k ≠ k := by
      by_contra! hf
      exact hσ (Equiv.ext hf)
    obtain ⟨k, hk⟩ := moved
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_cases hi : k = i
      · subst i
        exact ⟨σ k, hk, σ.injective.ne hk⟩
      · exact ⟨k, hi, hk⟩
    have hz : A b (σ j) j = 0 := by simp [hA, hj]
    rw [Finset.prod_eq_zero (f := fun l => A b (σ l) l)
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hz, zero_smul]

private def secondMatrix (S : Set (Vec (h+1))) : Mat (h+1) :=
  Matrix.of fun i j => ∫ z in S, z i * z j

private theorem secondMatrix_eq {S : Set (Vec (h+1))} (hv : volume.real S ≠ 0) :
    secondMatrix S = volume.real S • cov S := by
  ext i j
  simp [secondMatrix, cov, avg]
  field_simp

private theorem iso_mul_pow {S : Set (Vec (h+1))} (hv : volume.real S ≠ 0) :
    iso S * volume.real S ^ (h+3) = 12 ^ (h+1) * (secondMatrix S).det := by
  rw [iso, secondMatrix_eq hv, Matrix.det_smul, Fintype.card_fin,
    pow_add (volume.real S) (h+1) 2]
  field_simp

/-- At identity covariance, stationarity equates the derivative of the
raw trace with the volume derivative times the ambient dimension plus two. -/
theorem stationary_trace {K : ℝ → Set (Vec (h+1))} {D : Mat (h+1)} {v : ℝ}
    (hv : volume.real (K b) ≠ 0) (hc : cov (K b) = 1)
    (hstat : HasDerivAt (fun t => iso (K t)) 0 b)
    (hvol : HasDerivAt (fun t => volume.real (K t)) v b)
    (hd : ∀ i j, HasDerivAt (fun t => ∫ z in K t, z i * z j) (D i j) b) :
    D.trace = ((h : ℝ) + 3) * v := by
  have hscalar : secondMatrix (K b) = volume.real (K b) • (1 : Mat (h+1)) := by
    rw [secondMatrix_eq hv, hc]
  have hdet := hasDerivAt_det_scalar (A := fun t => secondMatrix (K t)) (D := D) hscalar hd
  have hmul := hstat.mul (hvol.fun_pow (h+3))
  have heq : (fun t => iso (K t) * volume.real (K t) ^ (h+3)) =ᶠ[𝓝 b]
      (fun t => 12 ^ (h+1) * (secondMatrix (K t)).det) := by
    filter_upwards [hvol.continuousAt.eventually_ne hv] with t ht
    exact iso_mul_pow ht
  have he := (hdet.const_mul (12 ^ (h+1))).unique (hmul.congr_of_eventuallyEq heq.symm)
  simp only [iso, hc, Matrix.det_one, mul_one, zero_mul, zero_add, Nat.cast_add, Nat.cast_ofNat,
    show h + 3 - 1 = h + 2 by omega, pow_add (volume.real (K b)) h 2] at he
  field_simp at he
  linarith

end Chord
end Segments
