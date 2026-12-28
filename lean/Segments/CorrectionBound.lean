-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Correction
public import Segments.PolynomialMap
public import Segments.Mass

@[expose] public section
noncomputable section

namespace Segments
namespace TentPoly

set_option autoImplicit false

/-! Appendix A.3. The square correction on the six gaps. -/

section Maps

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)

theorem map_correction (a b c h e t : R) :
    φ (correction a b c h e t) = correction (φ a) (φ b) (φ c) (φ h) (φ e) (φ t) := by
  simp only [correction, correctionSide, map_add, map_mul, map_sub, map_pow, map_ofNat]

theorem map_posPart (d : Fin 6 → R) : φ (posPart d) = posPart (φ ∘ d) := by
  simp only [posPart, Function.comp_apply, map_mul, map_pow, map_ofNat, map_span, map_correction]

theorem map_remPart (d : Fin 6 → R) : φ (remPart d) = remPart (φ ∘ d) := by
  rw [remPart, map_sub, map_P, map_posPart, remPart]

end Maps

/- Write the two triples using projections so we can treat their entries separately. -/
private theorem correction_eq {R : Type*} [CommRing R] (a b c h e t : R) :
    correction a b c h e t =
      let left := correctionSide a b c h e t
      let right := correctionSide t e h c b a
      left.1 + right.1 + 120 * (a-t)^2 *
        ((a*t)^3 * (left.2.1 + right.2.1 + b*e + 4*c*h) + left.2.2 + right.2.2) := by
  rfl

theorem correctionSide_nonneg {a b c h e t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hh : 0 ≤ h) (he : 0 ≤ e) (ht : 0 ≤ t) :
    0 ≤ (correctionSide a b c h e t).1 ∧
    0 ≤ (correctionSide a b c h e t).2.1 ∧
    0 ≤ (correctionSide a b c h e t).2.2 := by
  dsimp only [correctionSide]
  refine ⟨?_, ?_, ?_⟩ <;> positivity

theorem correction_nonneg {a b c h e t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hh : 0 ≤ h) (he : 0 ≤ e) (ht : 0 ≤ t) :
    0 ≤ correction a b c h e t := by
  obtain ⟨hp, hu, hv⟩ := correctionSide_nonneg ha hb hc hh he ht
  obtain ⟨hp', hu', hv'⟩ := correctionSide_nonneg ht he hh hc hb ha
  rw [correction_eq]
  dsimp only
  positivity

theorem posPart_nonneg (d : Fin 6 → ℝ) (hd : ∀ i, 0 ≤ d i) : 0 ≤ posPart d := by
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  have h3 := hd 3
  have h4 := hd 4
  have h5 := hd 5
  have hC := correction_nonneg h0 h1 h2 h3 h4 h5
  unfold posPart span
  positivity

open MvPolynomial

/-! Track the degree and mass together. Addition and subtraction require equal
degrees and add the two bounds. Multiplication adds degrees and multiplies bounds. -/

private structure GradedMass (p : Poly) (degree : ℕ) (bound : ℤ) : Prop where
  homogeneous : p.IsHomogeneous degree
  mass : Mass p bound

namespace GradedMass

variable {p q : Poly} {i j : ℕ} {a b : ℤ}

private theorem var (k : Fin 6) : GradedMass (X k) 1 1 :=
  ⟨isHomogeneous_X _ _, Mass.var k⟩

private theorem num (n : ℕ) : GradedMass (n : Poly) 0 (n : ℤ) :=
  ⟨by simpa using isHomogeneous_C (Fin 6) (n : ℤ), Mass.nat n⟩

private theorem add (hp : GradedMass p i a) (hq : GradedMass q i b) :
    GradedMass (p+q) i (a+b) :=
  ⟨hp.homogeneous.add hq.homogeneous, hp.mass.add hq.mass⟩

private theorem sub (hp : GradedMass p i a) (hq : GradedMass q i b) :
    GradedMass (p-q) i (a+b) :=
  ⟨hp.homogeneous.sub hq.homogeneous, hp.mass.sub hq.mass⟩

-- Infer the factors' degrees before matching the degree of the product.
@[elab_without_expected_type]
private theorem mul (hp : GradedMass p i a) (hq : GradedMass q j b) :
    GradedMass (p*q) (i+j) (a*b) :=
  ⟨hp.homogeneous.mul hq.homogeneous, hp.mass.mul hq.mass⟩

@[elab_without_expected_type]
private theorem pow (hp : GradedMass p i a) (k : ℕ) :
    GradedMass (p^k) (i*k) (a^k) :=
  ⟨hp.homogeneous.pow k, hp.mass.pow k⟩

-- Local notation keeps the proof in the same order as the defining expression.
local infixl:65 " +ᵍ " => GradedMass.add
local infixl:65 " -ᵍ " => GradedMass.sub
local infixl:70 " *ᵍ " => GradedMass.mul
local infixr:80 " ^ᵍ " => GradedMass.pow

private theorem side {a b c h e t : Poly}
    (ha : GradedMass a 1 1) (hb : GradedMass b 1 1) (hc : GradedMass c 1 1)
    (hh : GradedMass h 1 1) (he : GradedMass e 1 1) (ht : GradedMass t 1 1) :
    GradedMass (correctionSide a b c h e t).1 10 34736 ∧
    GradedMass (correctionSide a b c h e t).2.1 2 10 ∧
    GradedMass (correctionSide a b c h e t).2.2 8 122 := by
  have hq := num 3 *ᵍ (hb ^ᵍ 2 +ᵍ hh ^ᵍ 2) +ᵍ num 4 *ᵍ hc *ᵍ (hb +ᵍ hc +ᵍ hh) +ᵍ
    num 2 *ᵍ hb *ᵍ hh
  have hm := num 60 *ᵍ ha *ᵍ he *ᵍ (ha +ᵍ he) *ᵍ hq +ᵍ
    num 320 *ᵍ (he ^ᵍ 2 *ᵍ hb *ᵍ (hc ^ᵍ 2 +ᵍ hh ^ᵍ 2) +ᵍ
      ha ^ᵍ 2 *ᵍ hh *ᵍ (hb ^ᵍ 2 +ᵍ hc ^ᵍ 2)) +ᵍ
    num 176 *ᵍ ha *ᵍ he *ᵍ (hb +ᵍ hc +ᵍ hh) ^ᵍ 3
  have hs := ha *ᵍ he ^ᵍ 2 *ᵍ (ha -ᵍ he) ^ᵍ 2 *ᵍ hm
  have hu := num 2 *ᵍ hb ^ᵍ 2 +ᵍ num 3 *ᵍ hc ^ᵍ 2 +ᵍ num 3 *ᵍ hb *ᵍ hc +ᵍ num 2 *ᵍ hb *ᵍ hh
  have hf3 := num 2 *ᵍ hb ^ᵍ 3 +ᵍ hc ^ᵍ 3 +ᵍ hb ^ᵍ 2 *ᵍ (num 4 *ᵍ hc +ᵍ num 2 *ᵍ hh) +ᵍ
    num 9 *ᵍ hb *ᵍ (hc ^ᵍ 2 +ᵍ hc *ᵍ hh +ᵍ hh ^ᵍ 2) +ᵍ hc ^ᵍ 2 *ᵍ hh +ᵍ
    num 4 *ᵍ hc *ᵍ hh ^ᵍ 2 +ᵍ (num 6 *ᵍ hb +ᵍ num 4 *ᵍ hc +ᵍ hh) *ᵍ he ^ᵍ 2 +ᵍ
    (num 2 *ᵍ hc *ᵍ hh +ᵍ num 7 *ᵍ hb *ᵍ hh +ᵍ num 3 *ᵍ hb *ᵍ hc) *ᵍ he
  have hf4 := num 3 *ᵍ hc *ᵍ he ^ᵍ 3 +ᵍ num 6 *ᵍ hc *ᵍ hh ^ᵍ 2 *ᵍ he +ᵍ
    num 2 *ᵍ hc ^ᵍ 3 *ᵍ he +ᵍ num 6 *ᵍ hb *ᵍ he ^ᵍ 3 +ᵍ num 2 *ᵍ hb *ᵍ hh *ᵍ he ^ᵍ 2 +ᵍ
    num 24 *ᵍ hb *ᵍ hh ^ᵍ 2 *ᵍ he +ᵍ num 5 *ᵍ hb *ᵍ hc *ᵍ hh *ᵍ he
  have hg4 := num 4 *ᵍ hb ^ᵍ 2 *ᵍ hh ^ᵍ 2 +ᵍ hb *ᵍ hc *ᵍ he ^ᵍ 2 +ᵍ num 5 *ᵍ hb ^ᵍ 2 *ᵍ he ^ᵍ 2
  have hv := ha ^ᵍ 2 *ᵍ ht ^ᵍ 2 *ᵍ (ht *ᵍ hf3 +ᵍ hf4) +ᵍ ha *ᵍ ht ^ᵍ 3 *ᵍ hg4
  have hw := hb ^ᵍ 2 *ᵍ he ^ᵍ 3 *ᵍ (num 60 *ᵍ ha *ᵍ ht ^ᵍ 2 *ᵍ (ha -ᵍ ht) ^ᵍ 2 +ᵍ
    num 48 *ᵍ ha ^ᵍ 3 *ᵍ (ha -ᵍ num 3 *ᵍ ht) ^ᵍ 2)
  exact ⟨hs +ᵍ hw, hu, hv⟩

private theorem both {a b c h e t : Poly}
    (ha : GradedMass a 1 1) (hb : GradedMass b 1 1) (hc : GradedMass c 1 1)
    (hh : GradedMass h 1 1) (he : GradedMass e 1 1) (ht : GradedMass t 1 1) :
    GradedMass (correction a b c h e t) 10 198592 := by
  obtain ⟨hp, hu, hv⟩ := side ha hb hc hh he ht
  obtain ⟨hp', hu', hv'⟩ := side ht he hh hc hb ha
  have hf2 := hu +ᵍ hu' +ᵍ hb *ᵍ he +ᵍ num 4 *ᵍ hc *ᵍ hh
  rw [correction_eq]
  exact hp +ᵍ hp' +ᵍ num 120 *ᵍ (ha -ᵍ ht) ^ᵍ 2 *ᵍ
    ((ha *ᵍ ht) ^ᵍ 3 *ᵍ hf2 +ᵍ hv +ᵍ hv')

private theorem pos :
    GradedMass (posPart X) 17 (884736000 * 6^5 * 198592) := by
  have hL : GradedMass (span X) 1 6 := var 0 +ᵍ var 1 +ᵍ var 2 +ᵍ var 3 +ᵍ var 4 +ᵍ var 5
  have hC := both (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
  exact num 884736000 *ᵍ hL ^ᵍ 5 *ᵍ var 0 *ᵍ var 5 *ᵍ hC

end GradedMass

theorem posPart_isHomogeneous :
    (posPart (X : Fin 6 → MvPolynomial (Fin 6) ℤ)).IsHomogeneous 17 :=
  GradedMass.pos.homogeneous

theorem posPart_mass :
    Mass (posPart X) (884736000 * 6^5 * 198592) :=
  GradedMass.pos.mass

theorem posPart_bound : ∀ m : Fin 6 →₀ ℕ,
    |(posPart (X : Fin 6 → MvPolynomial (Fin 6) ℤ)).coeff m| ≤ (2 : ℤ)^70 := by
  intro m
  exact (posPart_mass.coeff_le m).trans (by norm_num)

end TentPoly
end Segments
