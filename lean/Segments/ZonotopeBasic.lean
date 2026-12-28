-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
namespace Segments

namespace Zono
variable {n m : ℕ}

/-- The matrix with columns given by the generating list. -/
def matrix (a : Fin m → Vec n) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j => a j i

theorem mulVec (a : Fin m → Vec n) (c : Vec m) :
    (matrix a).mulVec c = ∑ i, c i • a i := by
  ext j
  simp [Matrix.mulVec, dotProduct, matrix, Finset.sum_apply, mul_comm]

theorem image_cube (a : Fin m → Vec n) :
    zonotope a = (matrix a).mulVecLin '' cube m := by
  simp only [zonotope, Matrix.coe_mulVecLin, funext (mulVec a)]

theorem span_iff (a : Fin m → Vec n) :
    Submodule.span ℝ (range a) = ⊤ ↔ Function.Surjective (matrix a).mulVecLin := by
  rw [← LinearMap.range_eq_top, Matrix.range_mulVecLin]
  rfl

theorem card_le {a : Fin m → Vec n} (ha : Submodule.span ℝ (range a) = ⊤) : n ≤ m := by
  simpa using LinearMap.finrank_le_finrank_of_surjective ((span_iff a).mp ha)

theorem mem_cube {x : Vec m} : x ∈ cube m ↔ ∀ i, x i ∈ Icc (-1 : ℝ) 1 := by
  simp [cube, mem_Icc, Pi.le_def, forall_and]

theorem cube_nhds (m : ℕ) : cube m ∈ 𝓝 (0 : Vec m) := by
  refine mem_of_superset (Metric.closedBall_mem_nhds (0 : Vec m) one_pos) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact mem_cube.mpr fun i => abs_le.mp ((norm_le_pi_norm x i).trans hx)

theorem compact (a : Fin m → Vec n) : IsCompact (zonotope a) := by
  rw [image_cube]
  exact isCompact_Icc.image (matrix a).mulVecLin.continuous_of_finiteDimensional

theorem convex (a : Fin m → Vec n) : Convex ℝ (zonotope a) := by
  rw [image_cube]
  exact (convex_Icc _ _).linear_image _

theorem symm (a : Fin m → Vec n) (x : Vec n) :
    x ∈ zonotope a ↔ -x ∈ zonotope a := by
  have h : ∀ y ∈ zonotope a, -y ∈ zonotope a := by
    rw [image_cube]
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨-c, mem_cube.mpr (fun i => ?_), map_neg _ _⟩
    have := mem_cube.mp hc i
    simp only [Pi.neg_apply, mem_Icc] at *
    constructor <;> linarith [this.1, this.2]
  exact ⟨h x, fun hx => by simpa using h _ hx⟩

theorem full {a : Fin m → Vec n} (ha : Submodule.span ℝ (range a) = ⊤) :
    (interior (zonotope a)).Nonempty := by
  rw [image_cube]
  exact ⟨_, mem_interior_iff_mem_nhds.mpr
    (((matrix a).mulVecLin.isOpenMap_of_finiteDimensional ((span_iff a).mp ha)).image_mem_nhds
      (cube_nhds m))⟩

theorem vol_pos {a : Fin m → Vec n} (ha : Submodule.span ℝ (range a) = ⊤) :
    0 < volume.real (zonotope a) := by
  exact ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume (full ha)).trans_le (measure_mono interior_subset)).ne'
    (compact a).measure_lt_top.ne

theorem image {k : ℕ} (L : Vec n →ₗ[ℝ] Vec k) (a : Fin m → Vec n) :
    L '' zonotope a = zonotope (L ∘ a) := by
  simp [zonotope, Set.image_image, map_sum]

theorem split (a : Fin (m+1) → Vec n) (i : Fin (m+1)) :
    zonotope a = addSegment (zonotope (a ∘ i.succAbove)) (a i) 1 := by
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨_, ⟨c ∘ i.succAbove, mem_cube.mpr (fun j => mem_cube.mp hc _), rfl⟩,
      c i, mem_cube.mp hc i, ?_⟩
    dsimp only
    rw [Fin.sum_univ_succAbove _ i, add_comm]
    rfl
  · rintro ⟨_, ⟨c, hc, rfl⟩, t, ht, rfl⟩
    refine ⟨i.insertNth (α := fun _ => ℝ) t c, mem_cube.mpr ?_, ?_⟩
    · intro j
      induction j using Fin.succAboveCases i with
      | x => simpa using ht
      | p j => simpa using mem_cube.mp hc j
    · dsimp only
      rw [Fin.sum_univ_succAbove _ i, add_comm]
      simp [Function.comp]

theorem erase (a : Fin (m+1) → Vec n) (i : Fin (m+1)) :
    zonotope (Function.update a i 0) = zonotope (a ∘ i.succAbove) := by
  have h : (Function.update a i 0) ∘ i.succAbove = a ∘ i.succAbove := by
    ext j
    simp [Fin.succAbove_ne]
  rw [split _ i, h, Function.update_self]
  ext x
  simp [addSegment]
  exact fun _ => ⟨0, by norm_num⟩

theorem scale (V : Set (Vec n)) (e : Vec n) {b : ℝ} (hb : 0 < b) :
    addSegment V (b • e) 1 = addSegment V e b := by
  ext x
  constructor
  · rintro ⟨v, hv, t, ⟨ht, ht'⟩, rfl⟩
    refine ⟨v, hv, t*b, ⟨?_, ?_⟩, by rw [smul_smul]⟩ <;> nlinarith
  · rintro ⟨v, hv, t, ⟨ht, ht'⟩, rfl⟩
    refine ⟨v, hv, t/b, ⟨(le_div_iff₀ hb).mpr ?_, (div_le_iff₀ hb).mpr ?_⟩, ?_⟩
    · linarith
    · linarith
    · rw [smul_smul, div_mul_cancel₀ _ hb.ne']

theorem unit {x : Vec n} (hx : x ≠ 0) :
    ∃ (b : ℝ) (e : Vec n), 0 < b ∧ normSq e = 1 ∧ x = b • e := by
  have h : 0 < normSq x :=
    lt_of_le_of_ne (Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_self_nonneg (x i))
      (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  have hb := Real.sqrt_pos.2 h
  refine ⟨_, (Real.sqrt (normSq x))⁻¹ • x, hb, ?_, (smul_inv_smul₀ hb.ne' x).symm⟩
  rw [normSq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← mul_inv, Real.mul_self_sqrt h.le]
  exact inv_mul_cancel₀ h.ne'

end Zono

end Segments
