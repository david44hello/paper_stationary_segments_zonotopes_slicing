-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PolynomialMap
public import Segments.Mass

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace TentPoly

open MvPolynomial

/-- Simultaneous degree and absolute coefficient control. -/
structure Bound (p : Poly) (d : ℕ) (b : ℤ) : Prop where
  hom : p.IsHomogeneous d
  mass : Mass p b

namespace Bound
variable {p r : Poly} {a b : ℤ} {d e : ℕ}

theorem x (i : Fin 6) : Bound (X i) 1 1 :=
  ⟨isHomogeneous_X _ i, Mass.var i⟩

theorem scalar (n : ℕ) : Bound (n : Poly) 0 (n : ℤ) :=
  ⟨by simpa using (isHomogeneous_C (Fin 6) (n : ℤ)), Mass.nat n⟩

theorem zero (d : ℕ) : Bound 0 d 0 := ⟨isHomogeneous_zero _ _ _, Mass.zero⟩

theorem add (hp : Bound p d a) (hr : Bound r d b) : Bound (p+r) d (a+b) :=
  ⟨hp.hom.add hr.hom, hp.mass.add hr.mass⟩

theorem neg (hp : Bound p d a) : Bound (-p) d a :=
  ⟨hp.hom.neg, hp.mass.neg⟩

theorem sub (hp : Bound p d a) (hr : Bound r d b) : Bound (p-r) d (a+b) :=
  ⟨hp.hom.sub hr.hom, hp.mass.sub hr.mass⟩

theorem mul (hp : Bound p d a) (hr : Bound r e b) : Bound (p*r) (d+e) (a*b) :=
  ⟨hp.hom.mul hr.hom, hp.mass.mul hr.mass⟩

theorem pow (hp : Bound p d a) (k : ℕ) : Bound (p^k) (d*k) (a^k) :=
  ⟨hp.hom.pow k, hp.mass.pow k⟩

theorem weaken (hp : Bound p d a) (h : a ≤ b) : Bound p d b :=
  ⟨hp.hom, hp.mass.weaken h⟩

theorem bound_span : Bound (span X) 1 6 :=
  (((((x 0).add (x 1)).add (x 2)).add (x 3)).add (x 4)).add (x 5)

theorem bound_knot (i : Slot) : Bound (knots (span X) X i) 1 6 := by
  fin_cases i
  · change Bound (knots (span X) X 0) 1 6
    rw [show knots (span X) X 0 = (X 0 - X 1 - X 2 - X 3 - X 4 - X 5 : Poly) by
      simp [knots, span]
      ring]
    exact ((((((x 0).sub (x 1)).sub (x 2)).sub (x 3)).sub (x 4)).sub (x 5))
  · change Bound (knots (span X) X 1) 1 6
    rw [show knots (span X) X 1 = (X 0 + X 1 - X 2 - X 3 - X 4 - X 5 : Poly) by
      simp [knots, span]
      ring]
    exact ((((((x 0).add (x 1)).sub (x 2)).sub (x 3)).sub (x 4)).sub (x 5))
  · change Bound (knots (span X) X 2) 1 6
    rw [show knots (span X) X 2 = (X 0 + X 1 + X 2 - X 3 - X 4 - X 5 : Poly) by
      simp [knots, span]
      ring]
    exact ((((((x 0).add (x 1)).add (x 2)).sub (x 3)).sub (x 4)).sub (x 5))
  · change Bound (knots (span X) X 3) 1 6
    rw [show knots (span X) X 3 = (X 0 + X 1 + X 2 + X 3 - X 4 - X 5 : Poly) by
      simp [knots, span]
      ring]
    exact ((((((x 0).add (x 1)).add (x 2)).add (x 3)).sub (x 4)).sub (x 5))
  · change Bound (knots (span X) X 4) 1 6
    rw [show knots (span X) X 4 = (X 0 + X 1 + X 2 + X 3 + X 4 - X 5 : Poly) by
      simp [knots, span]
      ring]
    exact ((((((x 0).add (x 1)).add (x 2)).add (x 3)).add (x 4)).sub (x 5))

variable {L a₁ a₂ a₃ : Poly}
variable (hL : Bound L 1 6) (ha : Bound a₁ 1 6)
variable (hb : Bound a₂ 1 6) (hc : Bound a₃ 1 6)

include hL ha in
theorem bound_d : Bound (U1 0 360 180 L a₁) 3 (2^22) := by
  have piece0 {z : Poly} (hz : Bound z 1 6) :=
    (hz.pow 1).mul (((scalar 360).mul (hL)).add
      ((scalar 180).mul (hz)))
  have piece1 {z : Poly} (hz : Bound z 1 6) :=
    (hz.pow 1).mul (((scalar 360).mul (hL)).add
      (((scalar 180).neg).mul (hz)))
  have term0 := ((hL).sub (ha)).mul
    ((piece0 (ha)).sub (piece0 (hL.neg)))
  have term1 := ((hL).add (ha)).mul
    ((piece1 (hL)).sub (piece1 (ha)))
  exact ((term0).add (term1)).weaken (by decide +kernel)

include hL ha in
theorem bound_e : Bound (U1 2 120 90 L a₁) 5 (2^28) := by
  have piece0 {z : Poly} (hz : Bound z 1 6) :=
    ((hz).pow 3).mul (((scalar 120).mul (hL)).add
      ((scalar 90).mul (hz)))
  have piece1 {z : Poly} (hz : Bound z 1 6) :=
    ((hz).pow 3).mul (((scalar 120).mul (hL)).add
      (((scalar 90).neg).mul (hz)))
  have term0 := ((hL).sub (ha)).mul
    ((piece0 (ha)).sub (piece0 (hL.neg)))
  have term1 := ((hL).add (ha)).mul
    ((piece1 (hL)).sub (piece1 (ha)))
  exact ((term0).add (term1)).weaken (by decide +kernel)

include hL ha in
theorem bound_f : Bound (U1 4 72 60 L a₁) 7 (2^34) := by
  have piece0 {z : Poly} (hz : Bound z 1 6) :=
    ((hz).pow 5).mul (((scalar 72).mul (hL)).add
      ((scalar 60).mul (hz)))
  have piece1 {z : Poly} (hz : Bound z 1 6) :=
    ((hz).pow 5).mul (((scalar 72).mul (hL)).add
      (((scalar 60).neg).mul (hz)))
  have term0 := ((hL).sub (ha)).mul
    ((piece0 (ha)).sub (piece0 (hL.neg)))
  have term1 := ((hL).add (ha)).mul
    ((piece1 (hL)).sub (piece1 (ha)))
  exact ((term0).add (term1)).weaken (by decide +kernel)

include hL ha hb in
theorem bound_g : Bound (U2 1 90 60 45 L a₁ a₂) 6 (2^34) := by
  have piece0 {z : Poly} (hz : Bound z 1 6) :=
    ((hz).pow 2).mul ((((scalar 90).mul ((hL).pow 2)).add
      ((((scalar 2).mul (scalar 60)).mul (hL)).mul (hz))).add
      ((scalar 45).mul ((hz).pow 2)))
  have piece1 {z : Poly} (hz : Bound z 1 6) :=
    ((hz).pow 2).mul ((((scalar 90).mul ((hL).pow 2)).add
      (((zero 0).mul (hL)).mul (hz))).add
      (((scalar 45).neg).mul ((hz).pow 2)))
  have piece2 {z : Poly} (hz : Bound z 1 6) :=
    ((hz).pow 2).mul ((((scalar 90).mul ((hL).pow 2)).add
      (((((scalar 2).mul (scalar 60)).neg).mul (hL)).mul (hz))).add
      ((scalar 45).mul ((hz).pow 2)))
  have term0 := (((hL).sub (ha)).mul ((hL).sub (hb))).mul
    ((piece0 (ha)).sub (piece0 (hL.neg)))
  have term1 := (((hL).add (ha)).mul ((hL).sub (hb))).mul
    ((piece1 (hb)).sub (piece1 (ha)))
  have term2 := (((hL).add (ha)).mul ((hL).add (hb))).mul
    ((piece2 (hL)).sub (piece2 (hb)))
  exact (((term0).add (term1)).add (term2)).weaken (by decide +kernel)

include hL ha hb in
theorem bound_h : Bound (U2 3 45 36 30 L a₁ a₂) 8 (2^40) := by
  have piece0 {z : Poly} (hz : Bound z 1 6) :=
    ((hz).pow 4).mul ((((scalar 45).mul ((hL).pow 2)).add
      ((((scalar 2).mul (scalar 36)).mul (hL)).mul (hz))).add
      ((scalar 30).mul ((hz).pow 2)))
  have piece1 {z : Poly} (hz : Bound z 1 6) :=
    ((hz).pow 4).mul ((((scalar 45).mul ((hL).pow 2)).add
      (((zero 0).mul (hL)).mul (hz))).add
      (((scalar 30).neg).mul ((hz).pow 2)))
  have piece2 {z : Poly} (hz : Bound z 1 6) :=
    ((hz).pow 4).mul ((((scalar 45).mul ((hL).pow 2)).add
      (((((scalar 2).mul (scalar 36)).neg).mul (hL)).mul (hz))).add
      ((scalar 30).mul ((hz).pow 2)))
  have term0 := (((hL).sub (ha)).mul ((hL).sub (hb))).mul
    ((piece0 (ha)).sub (piece0 (hL.neg)))
  have term1 := (((hL).add (ha)).mul ((hL).sub (hb))).mul
    ((piece1 (hb)).sub (piece1 (ha)))
  have term2 := (((hL).add (ha)).mul ((hL).add (hb))).mul
    ((piece2 (hL)).sub (piece2 (hb)))
  exact (((term0).add (term1)).add (term2)).weaken (by decide +kernel)

include hL ha hb hc in
theorem bound_i : Bound (U3 0 120 60 40 30 L a₁ a₂ a₃) 7 (2^39) := by
  have piece0 {z : Poly} (hz : Bound z 1 6) :=
    (hz.pow 1).mul (((((scalar 120).mul ((hL).pow 3)).add
      ((((scalar 3).mul (scalar 60)).mul ((hL).pow 2)).mul (hz))).add
      ((((scalar 3).mul (scalar 40)).mul (hL)).mul ((hz).pow 2))).add
      ((scalar 30).mul ((hz).pow 3)))
  have piece1 {z : Poly} (hz : Bound z 1 6) :=
    (hz.pow 1).mul (((((scalar 120).mul ((hL).pow 3)).add
      (((scalar 60).mul ((hL).pow 2)).mul (hz))).add
      ((((scalar 40).neg).mul (hL)).mul ((hz).pow 2))).add
      (((scalar 30).neg).mul ((hz).pow 3)))
  have piece2 {z : Poly} (hz : Bound z 1 6) :=
    (hz.pow 1).mul (((((scalar 120).mul ((hL).pow 3)).add
      ((((scalar 60).neg).mul ((hL).pow 2)).mul (hz))).add
      ((((scalar 40).neg).mul (hL)).mul ((hz).pow 2))).add
      ((scalar 30).mul ((hz).pow 3)))
  have piece3 {z : Poly} (hz : Bound z 1 6) :=
    (hz.pow 1).mul (((((scalar 120).mul ((hL).pow 3)).add
      (((((scalar 3).mul (scalar 60)).neg).mul ((hL).pow 2)).mul (hz))).add
      ((((scalar 3).mul (scalar 40)).mul (hL)).mul ((hz).pow 2))).add
      (((scalar 30).neg).mul ((hz).pow 3)))
  have term0 := ((((hL).sub (ha)).mul ((hL).sub (hb))).mul ((hL).sub (hc))).mul
    ((piece0 (ha)).sub (piece0 (hL.neg)))
  have term1 := ((((hL).add (ha)).mul ((hL).sub (hb))).mul ((hL).sub (hc))).mul
    ((piece1 (hb)).sub (piece1 (ha)))
  have term2 := ((((hL).add (ha)).mul ((hL).add (hb))).mul ((hL).sub (hc))).mul
    ((piece2 (hc)).sub (piece2 (hb)))
  have term3 := ((((hL).add (ha)).mul ((hL).add (hb))).mul ((hL).add (hc))).mul
    ((piece3 (hL)).sub (piece3 (hc)))
  exact ((((term0).add (term1)).add (term2)).add (term3)).weaken (by decide +kernel)

include hL ha hb hc in
theorem bound_j : Bound (U3 2 40 30 24 20 L a₁ a₂ a₃) 9 (2^45) := by
  have piece0 {z : Poly} (hz : Bound z 1 6) :=
    ((hz).pow 3).mul (((((scalar 40).mul ((hL).pow 3)).add
      ((((scalar 3).mul (scalar 30)).mul ((hL).pow 2)).mul (hz))).add
      ((((scalar 3).mul (scalar 24)).mul (hL)).mul ((hz).pow 2))).add
      ((scalar 20).mul ((hz).pow 3)))
  have piece1 {z : Poly} (hz : Bound z 1 6) :=
    ((hz).pow 3).mul (((((scalar 40).mul ((hL).pow 3)).add
      (((scalar 30).mul ((hL).pow 2)).mul (hz))).add
      ((((scalar 24).neg).mul (hL)).mul ((hz).pow 2))).add
      (((scalar 20).neg).mul ((hz).pow 3)))
  have piece2 {z : Poly} (hz : Bound z 1 6) :=
    ((hz).pow 3).mul (((((scalar 40).mul ((hL).pow 3)).add
      ((((scalar 30).neg).mul ((hL).pow 2)).mul (hz))).add
      ((((scalar 24).neg).mul (hL)).mul ((hz).pow 2))).add
      ((scalar 20).mul ((hz).pow 3)))
  have piece3 {z : Poly} (hz : Bound z 1 6) :=
    ((hz).pow 3).mul (((((scalar 40).mul ((hL).pow 3)).add
      (((((scalar 3).mul (scalar 30)).neg).mul ((hL).pow 2)).mul (hz))).add
      ((((scalar 3).mul (scalar 24)).mul (hL)).mul ((hz).pow 2))).add
      (((scalar 20).neg).mul ((hz).pow 3)))
  have term0 := ((((hL).sub (ha)).mul ((hL).sub (hb))).mul ((hL).sub (hc))).mul
    ((piece0 (ha)).sub (piece0 (hL.neg)))
  have term1 := ((((hL).add (ha)).mul ((hL).sub (hb))).mul ((hL).sub (hc))).mul
    ((piece1 (hb)).sub (piece1 (ha)))
  have term2 := ((((hL).add (ha)).mul ((hL).add (hb))).mul ((hL).sub (hc))).mul
    ((piece2 (hc)).sub (piece2 (hb)))
  have term3 := ((((hL).add (ha)).mul ((hL).add (hb))).mul ((hL).add (hc))).mul
    ((piece3 (hL)).sub (piece3 (hc)))
  exact ((((term0).add (term1)).add (term2)).add (term3)).weaken (by decide +kernel)

end Bound
end TentPoly
end Segments
