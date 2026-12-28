-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section

open Set
namespace Segments

private theorem parallelepiped_of_two_coords
    {K : Set Plane} (A : Plane ≃ₗ[ℝ] Plane)
    (h : ∀ p : Plane, p ∈ K ↔
      A p 0 ∈ Icc (-1 : ℝ) 1 ∧ A p 1 ∈ Icc (-1 : ℝ) 1) :
    Parallelepiped K := by
  refine ⟨A.symm, Set.ext fun p => ?_⟩
  constructor
  · intro hp
    obtain ⟨h₀, h₁⟩ := (h p).mp hp
    refine ⟨A p, ?_, A.symm_apply_apply p⟩
    change (∀ i, -1 ≤ A p i) ∧ (∀ i, A p i ≤ 1)
    constructor
    · intro i
      fin_cases i
      · exact h₀.1
      · exact h₁.1
    · intro i
      fin_cases i
      · exact h₀.2
      · exact h₁.2
  · rintro ⟨q, hq, rfl⟩
    rw [h, A.apply_symm_apply]
    exact ⟨⟨hq.1 0, hq.2 0⟩, ⟨hq.1 1, hq.2 1⟩⟩

private def tentCoords (s c : ℝ) (hc : 0 < c) :
    Plane ≃ₗ[ℝ] Plane where
  toFun p :=
    ![p 0 - p 1 / c * (1 + s), p 0 + p 1 / c * (1 - s)]
  invFun q :=
    ![((1 - s) * q 0 + (1 + s) * q 1) / 2,
      c * (q 1 - q 0) / 2]
  map_add' p q := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' r p := by
    funext i
    fin_cases i <;> simp <;> ring
  left_inv p := by
    funext i
    fin_cases i <;> simp <;> field_simp [hc.ne'] <;> ring
  right_inv q := by
    funext i
    fin_cases i <;> simp <;> field_simp [hc.ne'] <;> ring

private def affineCoords (a b : ℝ) (hb : 0 < b) :
    Plane ≃ₗ[ℝ] Plane where
  toFun p := ![p 0, (p 1 - a * p 0) / b]
  invFun q := ![q 0, a * q 0 + b * q 1]
  map_add' p q := by
    funext i
    fin_cases i <;> simp
    ring
  map_smul' r p := by
    funext i
    fin_cases i <;> simp
    ring
  left_inv p := by
    funext i
    fin_cases i <;> simp
    field_simp [hb.ne']
    ring
  right_inv q := by
    funext i
    fin_cases i <;> simp
    field_simp [hb.ne']

theorem parallelepiped_of_tent_or_affine_strip
    {K : Set Plane} {g : ℝ → ℝ}
    (hK : ∀ p : Plane, p ∈ K ↔
      p 0 ∈ Icc (-1 : ℝ) 1 ∧
      p 1 ∈ Icc (-g (-(p 0))) (g (p 0)))
    (hg :
      (∃ s c : ℝ, -1 < s ∧ s < 1 ∧ 0 < c ∧
        ∀ x ∈ Icc (-1 : ℝ) 1,
          g x = c * min ((1 + x) / (1 + s))
                        ((1 - x) / (1 - s))) ∨
      (0 < g 0 ∧ ∃ a : ℝ,
        ∀ x ∈ Icc (-1 : ℝ) 1, g x = a * x + g 0)) :
    Parallelepiped K := by
  have negI {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
      -x ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
  rcases hg with ⟨s, c, hs₁, hs₂, hc, ht⟩ | ⟨hb, a, ha⟩
  · -- Interior tent
    have hp : 0 < 1 + s := by linarith
    have hm : 0 < 1 - s := by linarith
    have upper (t z : ℝ) (ht' : t ∈ Icc (-1 : ℝ) 1) :
        z ≤ g t ↔
          z / c * (1 + s) ≤ 1 + t ∧
          z / c * (1 - s) ≤ 1 - t := by
      rw [ht t ht', mul_comm c, ← div_le_iff₀ hc,
        le_min_iff, le_div_iff₀ hp, le_div_iff₀ hm]
    apply parallelepiped_of_two_coords (tentCoords s c hc)
    intro p
    rw [hK p]
    let x := p 0
    let y := p 1
    change
      (x ∈ Icc (-1 : ℝ) 1 ∧ y ∈ Icc (-g (-x)) (g x)) ↔
      (x - y / c * (1 + s) ∈ Icc (-1 : ℝ) 1 ∧
       x + y / c * (1 - s) ∈ Icc (-1 : ℝ) 1)
    have vertical (hx : x ∈ Icc (-1 : ℝ) 1) :
        y ∈ Icc (-g (-x)) (g x) ↔
        (x - y / c * (1 + s) ∈ Icc (-1 : ℝ) 1 ∧
         x + y / c * (1 - s) ∈ Icc (-1 : ℝ) 1) := by
      have hn : -g (-x) ≤ y ↔ -y ≤ g (-x) := by
        constructor <;> intro h <;> linarith only [h]
      rw [mem_Icc, hn, upper (-x) (-y) (negI hx), upper x y hx]
      simp only [mem_Icc, neg_div, neg_mul]
      constructor <;>
        rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;>
        constructor <;> constructor <;>
        linarith only [h₁, h₂, h₃, h₄]
    constructor
    · rintro ⟨hx, hy⟩
      exact (vertical hx).mp hy
    · intro h
      -- The two coordinate bounds already imply the horizontal bound.
      have hx : x ∈ Icc (-1 : ℝ) 1 := by
        rcases le_total 0 (y / c) with ht' | ht'
        · constructor
          · linarith only [h.1.1, mul_nonneg ht' hp.le]
          · linarith only [h.2.2, mul_nonneg ht' hm.le]
        · constructor
          · linarith only
              [h.2.1, mul_nonpos_of_nonpos_of_nonneg ht' hm.le]
          · linarith only
              [h.1.2, mul_nonpos_of_nonpos_of_nonneg ht' hp.le]
      exact ⟨hx, (vertical hx).mpr h⟩
  · -- Affine upper graph
    apply parallelepiped_of_two_coords (affineCoords a (g 0) hb)
    intro p
    rw [hK p]
    let x := p 0
    let y := p 1
    change
      (x ∈ Icc (-1 : ℝ) 1 ∧ y ∈ Icc (-g (-x)) (g x)) ↔
      (x ∈ Icc (-1 : ℝ) 1 ∧
       (y - a * x) / g 0 ∈ Icc (-1 : ℝ) 1)
    apply and_congr_right
    intro hx
    simp only [mem_Icc, ha (-x) (negI hx), ha x hx, mul_neg,
      le_div_iff₀ hb, div_le_iff₀ hb, neg_one_mul, one_mul]
    constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;>
      linarith only [hl, hu]

end Segments
