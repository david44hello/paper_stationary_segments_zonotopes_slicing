-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs
public import Segments.ZonotopeBasic

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
namespace Segments

namespace Zono
variable {h m : ℕ} {e : Vec (h+1)}
  {B : Matrix (Fin h) (Fin (h+1)) ℝ}

/-- Complete a unit direction to an orthonormal frame and discard its first row. -/
theorem projection (he : normSq e = 1) :
    ∃ B : Matrix (Fin h) (Fin (h+1)) ℝ, Projection e B := by
  let u : EuclideanSpace ℝ (Fin (h+1)) := WithLp.toLp 2 e
  have hu : inner ℝ u u = 1 := by
    rw [PiLp.inner_apply]
    simpa [u, normSq, dotProduct, sq] using he
  have ho : Orthonormal ℝ (({0} : Set (Fin (h+1))).domRestrict
      (fun _ : Fin (h+1) => u)) := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [Subsingleton.elim i j, ↓reduceIte]
    exact hu
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin (h+1)))
  have hb₀ : b 0 = u := hb 0 (Set.mem_singleton _)
  have hdot (i j : Fin (h+1)) :
      dotProduct (b i).ofLp (b j).ofLp = if i = j then 1 else 0 := by
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using orthonormal_iff_ite.mp b.orthonormal i j
  refine ⟨Matrix.of fun i j => (b i.succ).ofLp j, ?_, ?_⟩
  · ext i
    have hi := hdot i.succ 0
    simp only [hb₀, Fin.succ_ne_zero, ↓reduceIte] at hi
    exact hi
  · ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct] using hdot i.succ j.succ

theorem right_inv (p : Projection e B) (y : Vec h) :
    B.mulVecLin (B.transpose.mulVec y) = y := by
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, p.2, Matrix.one_mulVec]

theorem quotient {a : Fin (m+1) → Vec (h+1)}
    (ha : Submodule.span ℝ (range a) = ⊤) (i : Fin (m+1))
    (p : Projection e B) (hi : B.mulVecLin (a i) = 0) :
    ∃ d : Fin m → Vec h, Submodule.span ℝ (range d) = ⊤ ∧
      B.mulVec '' zonotope a = zonotope d := by
  let d := (B.mulVecLin ∘ a) ∘ i.succAbove
  refine ⟨d, (span_iff d).mpr ?_, ?_⟩
  · intro y
    obtain ⟨c, hc⟩ := (span_iff a).mp ha (B.transpose.mulVec y)
    refine ⟨c ∘ i.succAbove, ?_⟩
    have hcy := congrArg B.mulVecLin hc
    rw [right_inv p, Matrix.mulVecLin_apply (matrix a), mulVec, Fin.sum_univ_succAbove _ i,
      map_add, map_smul, hi, smul_zero, zero_add, map_sum] at hcy
    simp only [map_smul] at hcy
    rw [Matrix.mulVecLin_apply, mulVec]
    exact hcy
  · change B.mulVecLin '' zonotope a = _
    rw [image, ← erase]
    have hz : Function.update (B.mulVecLin ∘ a) i 0 = B.mulVecLin ∘ a :=
      by rw [← show (B.mulVecLin ∘ a) i = 0 from hi, Function.update_eq_self]
    rw [hz]


/-- First coordinate and remaining coordinates, in the order used for Fubini. -/
def coords (h : ℕ) : Vec (h+1) ≃ₗ[ℝ] ℝ × Vec h where
  toEquiv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (h+1) => ℝ) 0).toEquiv
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem coords_cube (h : ℕ) :
    coords h '' cube (h+1) = Icc (-1 : ℝ) 1 ×ˢ cube h := by
  ext ⟨r,y⟩
  constructor
  · rintro ⟨x,hx,hxy⟩
    rw [← hxy]
    exact ⟨mem_cube.mp hx 0, mem_cube.mpr fun i => mem_cube.mp hx i.succ⟩
  · rintro ⟨hr,hy⟩
    refine ⟨Fin.cons (α := fun _ => ℝ) r y, mem_cube.mpr ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hr
      | succ j => simpa using mem_cube.mp hy j
    · change (r, (Fin.cons (α := fun _ => ℝ) r y) ∘ Fin.succ) = _
      simp

/-- The transverse functional, scaled to unit half-width, and the projection
straighten an oblique prism to a product by an invertible linear map. -/
theorem prism_coordinates {K : Set (Vec (h+1))} (hp : Prism K e) (p : Projection e B) :
    ∃ L : Vec (h+1) ≃ₗ[ℝ] ℝ × Vec h, L '' K = Icc (-1 : ℝ) 1 ×ˢ (B.mulVec '' K) := by
  obtain ⟨S, l, b, _, _, hl, hs, hb, hk⟩ := hp
  let P := (b⁻¹ • l).prod B.mulVecLin
  have hP (x : Vec (h+1)) : P x = (l x / b, B.mulVecLin x) := by
    simp [P, div_eq_inv_mul]
  have hsurj : Function.Surjective P := by
    rintro ⟨r,y⟩
    let z := B.transpose.mulVec y
    refine ⟨z + (b*r - l z) • e, ?_⟩
    rw [hP, map_add, map_smul, hl, smul_eq_mul, mul_one, add_sub_cancel,
      mul_div_cancel_left₀ _ hb.ne', map_add, map_smul, show B.mulVecLin e = 0 from p.1,
      smul_zero, add_zero, show B.mulVecLin z = y from right_inv p _]
  have hd : Module.finrank ℝ (Vec (h+1)) = Module.finrank ℝ (ℝ × Vec h) := by
    simp [Module.finrank_prod, add_comm]
  refine ⟨LinearEquiv.ofBijective P
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hsurj, hsurj⟩, ?_⟩
  change P '' K = _
  ext ⟨r,y⟩
  constructor
  · rintro ⟨x,hx,heq⟩
    rw [← heq, hP]
    refine ⟨?_, ⟨x,hx,rfl⟩⟩
    rw [hk] at hx
    obtain ⟨v,hv,t,ht,rfl⟩ := hx
    change l _ / b ∈ Icc (-1 : ℝ) 1
    rw [map_add, map_smul, hs v hv, hl, smul_eq_mul, mul_one, zero_add]
    exact ⟨(le_div_iff₀ hb).mpr (by linarith [ht.1]),
      (div_le_iff₀ hb).mpr (by linarith [ht.2])⟩
  · rw [hk]
    rintro ⟨hr, _, ⟨v,hv,t,_,rfl⟩, heq⟩
    change r ∈ Icc (-1 : ℝ) 1 at hr
    change B.mulVecLin (v + t • e) = y at heq
    rw [map_add, map_smul, show B.mulVecLin e = 0 from p.1, smul_zero, add_zero] at heq
    refine ⟨v + (b*r) • e, ⟨v,hv,b*r,?_,rfl⟩, ?_⟩
    · constructor <;> nlinarith [hr.1, hr.2]
    · rw [hP, map_add, map_smul, hs v hv, hl, smul_eq_mul, mul_one, zero_add,
        mul_div_cancel_left₀ _ hb.ne', map_add, map_smul,
        show B.mulVecLin e = 0 from p.1, smul_zero, add_zero, heq]

theorem prism_lift {K : Set (Vec (h+1))} (p : Projection e B) (hp : Prism K e)
    (hq : Parallelepiped (B.mulVec '' K)) : Parallelepiped K := by
  obtain ⟨L,hL⟩ := prism_coordinates hp p
  obtain ⟨A,hA⟩ := hq
  let T := (LinearEquiv.refl ℝ ℝ).prodCongr A
  refine ⟨((coords h).trans T).trans L.symm, L.injective.image_injective ?_⟩
  rw [hL, hA, Set.image_image]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  conv_rhs => rw [← Set.image_image, coords_cube]
  ext ⟨r,y⟩
  constructor
  · rintro ⟨hr, z, hz, heq⟩
    exact ⟨(r,z), ⟨hr,hz⟩, Prod.ext rfl heq⟩
  · rintro ⟨⟨r',z⟩,⟨hr,hz⟩,heq⟩
    rw [← heq]
    exact ⟨hr,z,hz,rfl⟩

end Zono

end Segments
