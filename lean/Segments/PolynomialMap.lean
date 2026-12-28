-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PolynomialPerm

@[expose] public section
noncomputable section

namespace Segments
namespace TentPoly

set_option autoImplicit false

/-! Polynomial substitution, including the passage from integer coefficients
to evaluations in any commutative ring. -/

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)

theorem map_span (d : Fin 6 → R) : φ (span d) = span (φ ∘ d) := by
  simp only [span, Function.comp_apply, map_add]

theorem map_knots (L : R) (d : Fin 6 → R) : φ ∘ knots L d = knots (φ L) (φ ∘ d) := by
  funext i
  fin_cases i <;> simp [knots, map_ofNat]

theorem map_U1 (i : ℕ) (p q L a : R) :
    φ (U1 i p q L a) = U1 i (φ p) (φ q) (φ L) (φ a) := by
  simp [U1, diff, prim1]

theorem map_U2 (i : ℕ) (p q r L a b : R) :
    φ (U2 i p q r L a b) = U2 i (φ p) (φ q) (φ r) (φ L) (φ a) (φ b) := by
  simp [U2, diff, prim2, map_ofNat]

theorem map_U3 (i : ℕ) (p q r t L a b c : R) :
    φ (U3 i p q r t L a b c) = U3 i (φ p) (φ q) (φ r) (φ t) (φ L) (φ a) (φ b) (φ c) := by
  simp [U3, diff, prim3, map_ofNat]

theorem map_atKnots (L : R) (x : Slot → R) :
    φ (atKnots L x) = atKnots (φ L) (φ ∘ x) := by
  simp only [atKnots, sum5_eq, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [raw, sort2, sort3, insert3, tab2, tab3, tab_eq, Function.comp_apply,
    apply_ite φ, map_mul, map_add, map_sub, map_zero, map_ofNat, map_U1, map_U2, map_U3]

theorem map_P (d : Fin 6 → R) : φ (P d) = P (φ ∘ d) := by
  simp only [P, map_atKnots, map_knots, map_span]

/-- An explicit polynomial with integer coefficients in the six gap variables. -/
def integerPolynomial : MvPolynomial (Fin 6) ℤ := P MvPolynomial.X

theorem eval₂_integerPolynomial (d : Fin 6 → R) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) d integerPolynomial = P d := by
  rw [integerPolynomial, map_P]
  congr 1
  funext i
  simp

end TentPoly
end Segments
