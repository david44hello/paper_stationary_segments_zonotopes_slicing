-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.BoxDefs

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false
namespace FourPlane

-- Section 9, the supporting plane test.

open Box.Data (K eta)

section Test

variable {α : Type*} [Field α]

def B₁ (lam : α) : α := 1 + (1 + eta 4) * lam

def g (W lam ℓ t : α) : α :=
  (2 + lam) * ℓ^2 - 4 * B₁ lam * t * ℓ + 4 * (1 + eta 4) * B₁ lam * t^2 - K 4 * W

/-- The two coefficients of the tangent plane at (c,m). -/
def dEll (lam c m : α) : α := 2 * (2 + lam) * c - 4 * B₁ lam * m

def dT (lam c m : α) : α := 8 * (1 + eta 4) * B₁ lam * m - 4 * B₁ lam * c

def plane (W lam c m ℓ t : α) : α :=
  g W lam c m + dEll lam c m * (ℓ - c) + dT lam c m * (t - m)

/-- Restriction of the tangent plane to the line ℓ₀(t) = A + s t. -/
def G₀ (W lam A s c m t : α) : α := plane W lam c m (A + s * t) t

def L (W lam A s c m γ t : α) : α :=
  (6 - 4 * γ) * (A + s * t) + (2 - γ) * G₀ W lam A s c m t

def beta (lam s c m γ : α) : α :=
  (6 - 4 * γ) * s + (2 - γ) * (dEll lam c m * s + dT lam c m)

/-- Left hand side of (fourend) for the value v = L(t). -/
def fourend (z γ v t : α) : α :=
  (1 - t) * v - 6 * (1 - γ) * (t + z) - (1 + z) * (γ^2 / (1 + eta 3) + K 3 * z)

variable [LinearOrder α]

def center (lam A s m : α) : α := max (A + s * m) (2 * B₁ lam * m / (2 + lam))

def gamma (W z lam A s c m : α) : α :=
  max 0 (min 1 ((1 + eta 3) *
    (3 - (1 - m) / (1 + z) * (3 + 2 * (A + s * m) + G₀ W lam A s c m m / 2))))

def dip (β lo hi : α) : α := max 0 (-β) * (hi - lo)^2 / 4

/-- Section 9. W and z are upper bounds, lo and hi are the endpoints for t.
The last two arguments are the intercept and slope, in that order. -/
def planePass (W z lo hi lam A s : α) : Prop :=
  let m := (lo + hi) / 2
  let c := center lam A s m
  let γ := gamma W z lam A s c m
  let err := dip (beta lam s c m γ) lo hi
  let f := fun t => fourend z γ (L W lam A s c m γ t) t
  err < f lo ∧ err < f hi

instance (W z lo hi lam A s : α) : Decidable (planePass W z lo hi lam A s) := by
  unfold planePass
  infer_instance

end Test

/-- Exact transfer of both strict comparisons, including the max/min choices. -/
theorem planePass_cast (W z lo hi lam A s : ℚ) :
    planePass (W : ℝ) z lo hi lam A s ↔ planePass W z lo hi lam A s := by
  simp only [planePass]
  rw [← Rat.cast_lt (K := ℝ), ← Rat.cast_lt (K := ℝ)]
  simp only [fourend, dip, L, beta, gamma, G₀, plane, center, dEll, dT, g, B₁,
    eta, K, Box.Data.ratio]
  push_cast
  rfl

end FourPlane
end Segments
