-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PackedCode
public import Segments.Expansion
public import Segments.Signs
public import Segments.CorrectionBound
public import Segments.Polynomial

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

/-! The final sign check uses a single polynomial. We subtract an explicit
nonnegative expression consisting of squares with nonnegative weights. The
remaining integer coefficients are all nonnegative, certified simultaneously
using separated base-2¹²⁰ digits. -/

namespace TentPoly

open MvPolynomial

def remainderPolynomial : Poly := remPart X

theorem homogeneous : remainderPolynomial.IsHomogeneous 17 :=
  Bound.main.hom.sub posPart_isHomogeneous

theorem coeff_small (m : Fin 6 →₀ ℕ) :
    |remainderPolynomial.coeff m| < (2 : ℤ)^120 / 4 := by
  exact lt_of_le_of_lt ((Bound.main.mass.sub posPart_mass).coeff_le m) (by decide +kernel)

theorem certified_passes {b : ℕ} (h : certified b) :
    Packed.passes b 365637 (remPart (entries b)) := by
  have hm : Packed.padding b 365637 = mask b 365637 := rfl
  unfold Packed.passes
  rw [hm]
  exact h

theorem check_remainder :
    Packed.passes 120 365637 (eval (fun i => ((2 : ℤ)^120)^weights i) remainderPolynomial) := by
  have he : (eval (fun i => ((2 : ℤ)^120)^weights i)) ∘ (X : Fin 6 → Poly) = entries 120 := by
    funext i
    simp [entries]
  rw [remainderPolynomial, map_remPart, he]
  exact certified_passes signs

theorem remPart_nonneg (d : Fin 6 → ℝ) (hd : ∀ i, 0 ≤ d i) : 0 ≤ remPart d := by
  have h := Packed.eval₂_nonneg_of_and remainderPolynomial weights 120 365637
    (Packed.code_injOn _ homogeneous) (Packed.code_lt _ homogeneous)
    (fun m _ => coeff_small m) check_remainder d hd
  change 0 ≤ eval₂Hom (Int.castRingHom ℝ) d (remPart X) at h
  rw [map_remPart] at h
  simpa [Function.comp_def] using h

theorem nonneg : Nonneg := by
  intro d hd
  exact (posPart_nonneg d hd).trans (sub_nonneg.mp (remPart_nonneg d hd))

end TentPoly

theorem polar_nonnegative : PolarNonneg :=
  TentPoly.polarNonneg_of_nonneg TentPoly.nonneg

end Segments
