-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs
public import Segments.ZonotopeBasic
public import Segments.Ext.PaperLib.Geometry.Convex.ZonotopeVolume

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
namespace Segments

namespace Zono
variable {n m : ℕ}

theorem volume_formula (a : Fin m → Vec n) :
    volume.real (zonotope a) =
      ∑ e : Fin n ↪o Fin m, |((2 • matrix a : Matrix _ _ ℝ).submatrix id e).det| := by
  let Z := (2 • matrix a : Matrix (Fin n) (Fin m) ℝ)
  let U := {x : Vec n | ∃ c : Vec m, (∀ i ∈ Finset.univ, 0 ≤ c i ∧ c i ≤ 1) ∧
    ∑ i, c i • Z.col i = x}
  have hz (i : Fin m) : Z.col i = (2 : ℝ) • a i := by
    ext j
    simp [Z, Matrix.col, matrix, two_smul, two_mul]
  have he : zonotope a = (· + ∑ i, a i) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun i => (c i + 1)/2, fun i _ => ?_, ?_⟩
      · have h := mem_cube.mp hc i
        constructor <;> linarith [h.1, h.2]
      · dsimp only
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hz, smul_smul, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), add_smul, one_smul]
    · rintro ⟨c, hc, h⟩
      refine ⟨fun i => c i * 2 - 1, mem_cube.mpr (fun i => ?_), ?_⟩
      · have hi := hc i (Finset.mem_univ _)
        constructor <;> linarith [hi.1, hi.2]
      · dsimp only
        apply add_right_cancel (b := ∑ i, a i)
        dsimp only at h
        rw [← h, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hz, smul_smul, sub_smul, one_smul, sub_add_cancel]
  rw [Measure.real_def, he, measure_preimage_add_right]
  exact Convex.toReal_volume_zonotope Z

/-- The centered volume in the paper's convention for half-generators. -/
theorem volume_minors (a : Fin m → Vec n) :
    volume.real (zonotope a) =
      2 ^ n * ∑ e : Fin n ↪o Fin m, |((matrix a).submatrix id e).det| := by
  rw [volume_formula, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have he : (2 • matrix a : Matrix _ _ ℝ).submatrix id e =
      (2 : ℝ) • (matrix a).submatrix id e := by
    ext i j
    simp [two_smul, two_mul]
  rw [he, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ)^n)]

/-- Every minor survives exactly those deletions outside its column set. -/
theorem deletion_sum (a : Fin m → Vec n) :
    ∑ i, volume.real (zonotope (Function.update a i 0)) =
      ((m - n : ℕ) : ℝ) * volume.real (zonotope a) := by
  classical
  simp_rw [volume_formula]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  let s := Finset.univ.image e
  have hs : sᶜ.card = m - n := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ e.injective]
    simp
  let d := |((2 • matrix a : Matrix _ _ ℝ).submatrix id e).det|
  have hsum : (∑ i : Fin m, if i ∈ sᶜ then d else 0) = ((m - n : ℕ) : ℝ) * d := by
    rw [← Finset.sum_filter]
    rw [show Finset.univ.filter (· ∈ sᶜ) = sᶜ by ext; simp,
      Finset.sum_const, hs, nsmul_eq_mul]
  rw [← hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · simp only [Finset.mem_compl, hi, not_true_eq_false, ite_false]
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    rw [Matrix.det_eq_zero_of_column_eq_zero j, abs_zero]
    intro k
    simp [matrix]
  · simp only [Finset.mem_compl, hi, not_false_eq_true, ite_true]
    have he : (2 • matrix (Function.update a i 0) : Matrix _ _ ℝ).submatrix id e =
        (2 • matrix a : Matrix _ _ ℝ).submatrix id e := by
      ext k j
      have h : e j ≠ i := fun hj => hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
      simp [matrix, h]
    rw [he]

/-- Sum of all deletion fractions, with zero and repeated columns allowed. -/
theorem deletion_fraction_sum {a : Fin m → Vec n} (ha : Submodule.span ℝ (range a) = ⊤) :
    ∑ i, volume.real (zonotope (Function.update a i 0)) / volume.real (zonotope a) =
      (m : ℝ) - n := by
  rw [← Finset.sum_div, deletion_sum, Nat.cast_sub (card_le ha), mul_div_cancel_right₀ _
    (vol_pos ha).ne']

/-- Any zero column would give deletion fraction one. The averaged small
deletion is therefore already in a nonzero direction. -/
theorem small_deletion (hn : 1 ≤ n) (hm : m ≤ n + 6)
    {a : Fin m → Vec n} (ha : Submodule.span ℝ (range a) = ⊤) :
    ∃ i, a i ≠ 0 ∧ volume.real (zonotope (Function.update a i 0)) ≤
      6 / ((n : ℝ) + 6) * volume.real (zonotope a) := by
  have hnm := card_le ha
  have hm' : (m : ℝ) ≤ n + 6 := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := vol_pos ha
  have h : ∑ i, volume.real (zonotope (Function.update a i 0)) ≤
      ∑ _i : Fin m, 6 / ((n : ℝ) + 6) * volume.real (zonotope a) := by
    rw [deletion_sum, Nat.cast_sub hnm, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hp.le
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith
  have : NeZero m := ⟨by omega⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
  refine ⟨i, ?_, hi⟩
  intro hi0
  rw [← hi0, Function.update_eq_self] at hi
  exact (mul_lt_of_lt_one_left hp ((div_lt_one (by positivity)).mpr (by linarith))).not_ge hi

end Zono

end Segments
