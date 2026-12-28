-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

def tent (s x : ℝ) : ℝ :=
  if s = -1 then (1 - x) / 2 else if s = 1 then (1 + x) / 2
  else min ((1+x)/(1+s)) ((1-x)/(1-s))

/-- The moments M(i,j) with separate slots for the j factors. -/
def polarM1 (i : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in Icc (-1 : ℝ) 1, x ^ i * f x

def polarM2 (i : ℕ) (f g : ℝ → ℝ) : ℝ :=
  (∫ x in Icc (-1 : ℝ) 1, x ^ i * f x * g x) / 2

def polarM3 (i : ℕ) (f g h : ℝ → ℝ) : ℝ :=
  (∫ x in Icc (-1 : ℝ) 1, x ^ i * f x * g x * h x) / 3

/-- The planar gap, with the normalization of Appendix A. -/
def planarGap (g : ℝ → ℝ) : ℝ :=
  let D := polarM1 0 g
  let E := polarM1 2 g
  let F := polarM1 4 g
  let G := polarM2 1 g g
  let H := polarM2 3 g g
  let I := polarM3 0 g g g
  let J := polarM3 2 g g g
  14 * E * (E * I - G ^ 2) - 5 * D * (F * I - 2 * G * H + E * J)

/-- One assignment of the five slots, in the block order of Appendix A. -/
def polarRaw (f : Fin 5 → ℝ → ℝ) : ℝ :=
  14 * (polarM1 2 (f 0) * polarM1 2 (f 1) * polarM3 0 (f 2) (f 3) (f 4)
      - polarM1 2 (f 0) * polarM2 1 (f 1) (f 2) * polarM2 1 (f 3) (f 4))
  - 5 * (polarM1 0 (f 0) * polarM1 4 (f 1) * polarM3 0 (f 2) (f 3) (f 4)
      - 2 * polarM1 0 (f 0) * polarM2 1 (f 1) (f 2) * polarM2 3 (f 3) (f 4)
      + polarM1 0 (f 0) * polarM1 2 (f 1) * polarM3 2 (f 2) (f 3) (f 4))

def polarB (f : Fin 5 → ℝ → ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin 5), polarRaw (f ∘ σ)) / 120

def polarTent (s : Fin 5 → ℝ) : ℝ := polarB (tent ∘ s)

/-- Finite input for the sign. Equal interior knots are allowed. -/
def PolarNonneg : Prop :=
  ∀ s : Fin 5 → ℝ, Monotone s → (∀ i, s i ∈ Ioo (-1 : ℝ) 1) → 0 ≤ polarTent s

/-- The one-sided strictness test (the other side follows by reflection). -/
def PolarStrict : Prop :=
  ∀ s t : ℝ, -1 ≤ s → s < t → t < 1 → 0 < polarTent ![s, s, s, s, t]

end Segments
