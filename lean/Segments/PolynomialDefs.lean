-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section

namespace Segments
namespace TentPoly

set_option autoImplicit false

/-! Appendix A.3. All comparisons in these formulas are on fixed slot indices.
The inputs in the ring are used only in polynomial operations. -/

variable {R : Type*} [CommRing R]

def span (d : Fin 6 → R) : R := d 0 + d 1 + d 2 + d 3 + d 4 + d 5

/-- Knot index 0 here corresponds to x₁ in the paper. -/
def knots (L : R) (d : Fin 6 → R) : Fin 5 → R :=
  let a := -L + 2 * d 0
  let b := a + 2 * d 1
  let c := b + 2 * d 2
  let e := c + 2 * d 3
  ![a, b, c, e, e + 2 * d 4]

/-- Primitive for a single tent piece, with sign encoded in q. -/
def prim1 (i : ℕ) (p q L x : R) : R :=
  x^(i+1) * (p*L + q*x)

/-- The middle coefficient vanishes between the two knots. -/
def prim2 (i : ℕ) (p q r L x : R) : R :=
  x^(i+1) * (p*L^2 + q*L*x + r*x^2)

def prim3 (i : ℕ) (p q r t L x : R) : R :=
  x^(i+1) * (p*L^3 + q*L^2*x + r*L*x^2 + t*x^3)

def diff (f : R → R) (a b : R) : R := f b - f a

/-- The parameters p,q,... are 360 divided by the block length and the
successive integration exponents, supplied as literals below. -/
def U1 (i : ℕ) (p q L a : R) : R :=
  (L-a) * diff (prim1 i p q L) (-L) a +
  (L+a) * diff (prim1 i p (-q) L) a L

def U2 (i : ℕ) (p q r L a b : R) : R :=
  (L-a)*(L-b) * diff (prim2 i p (2*q) r L) (-L) a +
  (L+a)*(L-b) * diff (prim2 i p 0 (-r) L) a b +
  (L+a)*(L+b) * diff (prim2 i p (-(2*q)) r L) b L

def U3 (i : ℕ) (p q r t L a b c : R) : R :=
  (L-a)*(L-b)*(L-c) * diff (prim3 i p (3*q) (3*r) t L) (-L) a +
  (L+a)*(L-b)*(L-c) * diff (prim3 i p q (-r) (-t) L) a b +
  (L+a)*(L+b)*(L-c) * diff (prim3 i p (-q) (-r) t L) b c +
  (L+a)*(L+b)*(L+c) * diff (prim3 i p (-(3*q)) (3*r) (-t) L) c L

abbrev Slot := Fin 5

/-- Tabulate the moments once, using only strictly increasing index tuples.
Distinct indices may have identical knot values. -/
def tab {α : Type*} (f : Slot → α) : Slot → α := ![f 0, f 1, f 2, f 3, f 4]

def tab2 (f : Slot → Slot → R) : Slot → Slot → R :=
  tab fun a => tab fun b => if a < b then f a b else 0

def tab3 (f : Slot → Slot → Slot → R) : Slot → Slot → Slot → R :=
  tab fun a => tab fun b => tab fun c => if a < b ∧ b < c then f a b c else 0

def sort2 (f : Slot → Slot → R) (a b : Slot) : R :=
  if a < b then f a b else f b a

def insert3 (f : Slot → Slot → Slot → R) (a b c : Slot) : R :=
  if b < c then f a b c else if a < c then f a c b else f c a b

def sort3 (f : Slot → Slot → Slot → R) (a b c : Slot) : R :=
  if a < b then insert3 f a b c else insert3 f b a c

/-- Small fixed permutation sums. At each step swap the first slot with
the selected one, then permute the remaining slots. -/
def sum2 (f : Slot → Slot → R) (a b : Slot) : R :=
  f a b + f b a

def sum3 (f : Slot → Slot → Slot → R) (a b c : Slot) : R :=
  sum2 (f a) b c + sum2 (f b) a c + sum2 (f c) b a

def sum4 (f : Slot → Slot → Slot → Slot → R) (a b c d : Slot) : R :=
  sum3 (f a) b c d + sum3 (f b) a c d + sum3 (f c) b a d + sum3 (f d) b c a

def sum5 (f : Slot → Slot → Slot → Slot → Slot → R) : R :=
  sum4 (f 0) 1 2 3 4 + sum4 (f 1) 0 2 3 4 + sum4 (f 2) 1 0 3 4 +
  sum4 (f 3) 1 2 0 4 + sum4 (f 4) 1 2 3 0

def raw (D E F : Slot → R) (G H : Slot → Slot → R) (I J : Slot → Slot → Slot → R)
    (a b c d e : Slot) : R :=
  14 * (E a * E b * I c d e - E a * G b c * G d e) -
  5 * (D a * F b * I c d e - 2 * D a * G b c * H d e + D a * E b * J c d e)

/-- The unaveraged polynomial in L and the five ordered knot coordinates. -/
def atKnots (L : R) (x : Slot → R) : R :=
  let D := tab fun a => U1 0 360 180 L (x a)
  let E := tab fun a => U1 2 120 90 L (x a)
  let F := tab fun a => U1 4 72 60 L (x a)
  let G := tab2 fun a b => U2 1 90 60 45 L (x a) (x b)
  let H := tab2 fun a b => U2 3 45 36 30 L (x a) (x b)
  let I := tab3 fun a b c => U3 0 120 60 40 30 L (x a) (x b) (x c)
  let J := tab3 fun a b c => U3 2 40 30 24 20 L (x a) (x b) (x c)
  sum5 (raw D E F (sort2 G) (sort2 H) (sort3 I) (sort3 J))

/-- Appendix A.3, P in the six gaps d₀,...,d₅, with all denominators cleared. -/
def P (d : Fin 6 → R) : R :=
  let L := span d
  atKnots L (knots L d)

def Nonneg : Prop := ∀ d : Fin 6 → ℝ, (∀ i, 0 ≤ d i) → 0 ≤ P d

end TentPoly
end Segments
