-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.MomentsQ
public import Segments.Subdivision

@[expose] public section
noncomputable section
namespace Segments
namespace ThreeTest

set_option autoImplicit false

-- Rational terminal tests of Section 7.
open Subdivision

/-- Quantities at a single c endpoint. The reciprocal alone is rounded. -/
structure Endpt where
  P : ℚ
  m : ℚ
  z : ℚ
  F3 : ℚ
  F5 : ℚ
  W : ℚ
deriving Repr

def ceil11 (x : ℚ) : ℚ := ⌈100000000000*x⌉₊ / (100000000000 : ℚ)

def endpoint (c : ℚ) : Endpt :=
  let P := Cap.Pq 2 c
  let f := Cap.Fq 2 c (1/3) (2/3)
  ⟨P, c*P, f 2-1, f 3, f 5, ceil11 (Cap.W12Rat 2 P c (1/3) (2/3))⟩

/-- Independent bounds used on the rectangle. -/
structure Bounds where
  l : ℚ
  r : ℚ
  uL : ℚ
  uR : ℚ
  z : ℚ
  W : ℚ
  F3L : ℚ
  F3R : ℚ
  F5L : ℚ
  E : ℚ
  δ : ℚ
  m : ℚ
deriving Repr

def bounds (a b : Endpt) (l r : ℚ) : Bounds :=
  ⟨l, r, (1-r)/(1+b.z), (1-l)/(1+a.z), b.z, b.W,
    a.F3, b.F3, a.F5, a.F3-(1+a.z), min (1/3) (1/(5*a.P)), b.m⟩

def corners (d : Bounds) (s e : ℚ) : ℚ :=
  let A := 2-1/s
  let U := (d.E-e)/s
  min (A*d.l) (A*d.r) + min (U*d.uL) (U*d.uR)

/-- Each shift separates into two affine terms, so its four-corner
minimum is the sum of two two-point minima. -/
def B0 (d : Bounds) : ℚ :=
  max 0 (max (corners d (1/2) (3/20*d.z))
    (corners d (1/3+2/3*d.δ) (6*d.m*(2/3)^3*d.δ^4*(66/25))))

def gamma (d : Bounds) (B : ℚ) : ℚ :=
  let t := (d.l+d.r)/2
  min (1/2) (7/4 * (2 - (1-t)*(2+t+B)/(1+d.z)))

def rev (z B γ t : ℚ) : ℚ :=
  let u := (1-t)/(1+z)
  2*(1-γ)*u*(t+B)+(4*γ-2)*(1-u)-4*γ^2/7-2*z

def R0 (d : Bounds) (B : ℚ) : ℚ :=
  let f := rev d.z B (gamma d B)
  min (f d.l) (f d.r)

/-- Equation (threegain), including the positive part in W₀. -/
def gain (j g : ℚ) : ℚ :=
  let b := 5*j/8 + g/4
  let h := 5/3 * max (b*(28/5)-5*j/4-2/3) 0
  let p := 5*b*h^2/165
  2*(h^3/165+2*p/5-15*p^2/g^2)

/-- Descend from (base + n)/100 to base/100. Return zero on failure. -/
def pick (base : ℕ) (ok : ℚ → Bool) : ℕ → ℚ
  | 0 => let x : ℚ := (base : ℚ)/100
         if ok x then x else 0
  | n+1 => let x : ℚ := ↑(base+(n+1))/100
           if ok x then x else pick base ok n

def jExpr (T j : ℚ) : ℚ := 7/4*j^2-2*j+2-(4-2*j)/T

def gainTest (z u T R : ℚ) : Bool :=
  let g := pick 25 (fun x => decide (x^2 ≤ (u*T)^2 - 4*u)) 25
  let j := pick 20 (fun x => decide (2*z < jExpr T x)) 8
  decide (-1/200 < R) && decide (z ≤ 7/80) && decide (2-u*T ≤ 8/25) &&
    decide (2 ≤ u*T^2) && decide (0 < g) && decide (0 < j) && decide (0 < R + gain j g)

def alphaAt (d : Bounds) (B u : ℚ) : ℚ :=
  let w : ℚ := 9/25
  4/5*u^2*d.F5L + 4*u*w^2*(3*(1-u*d.F3R)-2*w*(2*d.r-B))

def clip (d : Bounds) (B : ℚ) : ℚ :=
  min (9/10) (max 0 (min (alphaAt d B d.uL) (alphaAt d B d.uR)))

def N0 (d : Bounds) (B F : ℚ) : ℚ :=
  let K : ℚ := 183/70
  let η : ℚ := 110/219
  let r := 1+2*η
  let lam := F / (K-(1+η)*F)
  B+B^2+r*d.l^2+lam/2*(max (r*d.l-B) 0)^2-K*d.W/2

/-- The five tests in order. The t upper bound is checked locally so
that Subdivision.Rect.Range suffices throughout the tree. -/
def test (d : Bounds) : Bool :=
  let B := B0 d
  let R := R0 d B
  let F := clip d B
  let N := N0 d B F
  decide (d.r ≤ 1/2) &&
    (decide (1 < d.uL*d.F3L) || decide (219/70*d.W < 4*d.l^2) ||
     decide (0 < R) || gainTest d.z d.uL (2+d.l+B) R ||
     decide ((219/70-F)*d.W < 4*d.l^2) ||
     decide (d.r^2+d.z < min ((1-d.l)*N) ((1-d.r)*N)))

def passEnds (a b : Endpt) (l r : ℚ) : Bool := test (bounds a b l r)

def pass (p : Rect) : Bool := passEnds (endpoint p.a) (endpoint p.b) p.l p.m

def start : Rect := ⟨0, 1, 3/40, 1/2⟩

def direction (p : Rect) : Bool := decide (2*(p.m-p.l) < p.b-p.a)

def verified : Bool := tree pass direction 38 start

end ThreeTest
end Segments

