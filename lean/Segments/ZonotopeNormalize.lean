-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs
public import Segments.ZonotopeBasic

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
namespace Segments

namespace Zono
variable {n m : ℕ}

def frames (n m : ℕ) : Set (Fin m → Vec n) :=
  {a | matrix a * (matrix a).transpose = 1}

theorem span_frame {a : Fin m → Vec n} (ha : a ∈ frames n m) :
    Submodule.span ℝ (range a) = ⊤ := by
  apply (span_iff a).mpr
  intro y
  refine ⟨(matrix a).transpose.mulVec y, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, (show _ = _ from ha), Matrix.one_mulVec]

open scoped MatrixOrder in
private theorem factor (M : Mat n) (hM : M.PosDef) :
    ∃ T : Mat n, T * M * T.transpose = 1 ∧ IsUnit T.det := by
  obtain ⟨T, hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.inv.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hT
  have hh : (M * T.transpose) * T = 1 := by
    rw [Matrix.mul_assoc, ← hT, Matrix.mul_nonsing_inv M (Matrix.isUnit_iff_isUnit_det M |>.mp hM.isUnit)]
  exact ⟨T, by rw [Matrix.mul_assoc]; exact mul_eq_one_comm.mp hh,
    Matrix.isUnit_det_of_left_inverse hh⟩

theorem normalize {a : Fin m → Vec n} (ha : Submodule.span ℝ (range a) = ⊤) :
    ∃ A : Vec n ≃ₗ[ℝ] Vec n, (A ∘ a) ∈ frames n m := by
  let W := matrix a
  have hs : Function.Surjective W.mulVec := (span_iff a).mp ha
  obtain ⟨R, hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  have hi : Function.Injective (fun v => Matrix.vecMul v W) := by
    intro x y h
    have hh := congrArg (fun z => Matrix.vecMul z R) h
    simpa only [Matrix.vecMul_vecMul, hR, Matrix.vecMul_one] using hh
  have hp := Matrix.PosDef.mul_conjTranspose_self W hi
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hp
  obtain ⟨T, hT, ht⟩ := factor _ hp
  let A := T.toLinearEquiv' (T.invertibleOfIsUnitDet ht)
  have hA : matrix (A ∘ a) = T * W := by
    ext i j
    rfl
  refine ⟨A, ?_⟩
  change matrix _ * (matrix _).transpose = _
  rw [hA, Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc T W, hT]

theorem compact_frames (n m : ℕ) : IsCompact (frames n m) := by
  have h : IsClosed (frames n m) := by
    apply isClosed_eq (g := fun _ => (1 : Mat n)) _ continuous_const
    change Continuous (fun a : Fin m → Vec n => matrix a * (matrix a).transpose)
    apply continuous_matrix
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, matrix, Matrix.of_apply]
    fun_prop
  refine (isCompact_Icc (a := fun _ : Fin m => fun _ : Fin n => (-1 : ℝ))
    (b := fun _ _ => 1)).of_isClosed_subset h ?_
  intro a ha
  have bound (i : Fin n) (j : Fin m) : |a j i| ≤ 1 := by
    have hd := congrArg (fun M : Mat n => M i i)
      (show matrix a * (matrix a).transpose = 1 from ha)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
      matrix, Matrix.of_apply] at hd
    have hle := Finset.single_le_sum (f := fun k => a k i * a k i)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
    rw [hd] at hle
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  exact ⟨fun j i => (abs_le.mp (bound i j)).1, fun j i => (abs_le.mp (bound i j)).2⟩

end Zono

end Segments
