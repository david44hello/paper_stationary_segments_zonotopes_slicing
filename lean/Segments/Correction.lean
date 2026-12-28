-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PolynomialDefs

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace TentPoly
variable {R : Type*} [CommRing R]

def correctionSide (a b c h e t : R) : R × R × R :=
  let q := 3 * (b^2 + h^2) + 4*c*(b+c+h) + 2*b*h
  let m :=
    60*a*e*(a+e)*q +
    320*(e^2*b*(c^2+h^2) + a^2*h*(b^2+c^2)) +
    176*a*e*(b+c+h)^3
  let s := a*e^2*(a-e)^2*m
  let u := 2*b^2 + 3*c^2 + 3*b*c + 2*b*h
  let f3 :=
    2*b^3 + c^3 + b^2*(4*c+2*h) +
    9*b*(c^2+c*h+h^2) + c^2*h + 4*c*h^2 +
    (6*b+4*c+h)*e^2 + (2*c*h+7*b*h+3*b*c)*e
  let f4 :=
    3*c*e^3 + 6*c*h^2*e + 2*c^3*e + 6*b*e^3 +
    2*b*h*e^2 + 24*b*h^2*e + 5*b*c*h*e
  let g4 := 4*b^2*h^2 + b*c*e^2 + 5*b^2*e^2
  let v := a^2*t^2*(t*f3+f4) + a*t^3*g4
  let w := b^2*e^3*(60*a*t^2*(a-t)^2 + 48*a^3*(a-3*t)^2)
  (s+w, u, v)

def correction (a b c h e t : R) : R :=
  let (p,u,v) := correctionSide a b c h e t
  let (p',u',v') := correctionSide t e h c b a
  p + p' + 120*(a-t)^2*((a*t)^3*(u+u'+b*e+4*c*h)+v+v')


def posPart (d : Fin 6 → R) : R :=
  884736000 * span d ^ 5 * d 0 * d 5 * correction (d 0) (d 1) (d 2) (d 3) (d 4) (d 5)

def remPart (d : Fin 6 → R) : R := P d - posPart d

def weights : Fin 6 → ℕ := ![0,1,18,18727,19956,21508]

def entries (bits : ℕ) : Fin 6 → ℤ := fun i => ((2:ℕ)^bits : ℤ) ^ weights i

def mask (bits N : ℕ) : ℕ := (2 ^ bits) / 2 * (((2 ^ bits) ^ N - 1) / (2 ^ bits - 1))

def certified (bits : ℕ) : Prop :=
  let m := mask bits 365637
  ((remPart (entries bits) + (m:ℤ)).toNat &&& m) = m

end TentPoly
end Segments
