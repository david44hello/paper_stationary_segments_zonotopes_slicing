-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
namespace Cap

/-- Average survival on the unit interval, including the limit parameter 0. -/
def P (h : ℕ) (c : ℝ) : ℝ := ∫ a in (0 : ℝ)..1, (1 - c * a) ^ h

def m (h : ℕ) (c : ℝ) : ℝ := c * P h c

/-- Variance by the second moment survival integral. -/
def v (h : ℕ) (c : ℝ) : ℝ :=
  2 / P h c ^ 2 * (∫ a in (0 : ℝ)..1, a * (1 - c * a) ^ h) - 1

/-- The survival on the nonnegative axis. The upper endpoint is included. -/
def survival (h : ℕ) (c : ℝ) : ℝ → ℝ :=
  (Icc 0 (1 / P h c)).indicator (fun a => (1 - m h c * a) ^ h)

/-- Expectation for the normalized capped law, including the endpoint atom.
At c = 0 the atom is the entire law. -/
def expect (h : ℕ) (c : ℝ) (g : ℝ → ℝ) : ℝ :=
  (∫ a in (0 : ℝ)..(1 / P h c), g a * ((h : ℝ) * m h c * (1 - m h c * a) ^ (h - 1))) +
    (1 - c) ^ h * g (1 / P h c)

def F (h : ℕ) (c d D : ℝ) (i : ℤ) : ℝ :=
  expect h c (fun a => (d + D * a) ^ i)

def S {h : ℕ} (Q : Set (Vec h)) (f : Vec h → ℝ) (a : ℝ) : ℝ :=
  volume.real {x ∈ Q | a ≤ f x} / volume.real Q

end Cap
end Segments
