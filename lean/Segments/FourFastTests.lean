-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FourFastLine
public import Segments.FourExtra

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false

-- Trace, eigenvalue and supporting plane tests for Section 9.
namespace FourFast
open Fast Subdivision

def den (f : Q) : Q := K 4 - (eta 4).plus 1 * f
def traceCap : Q := (K 4 - (1 - ratio 4).scale 4).scale 4
def tracePass (p : Rect) (f : Q) : Bool :=
  ((traceCap - f) * (endpoints p).Wu).lt ((tl p).sq.scale 4)

@[simp] theorem val_den (f : Q) : (den f).val = Four.den f.val := by
  simp [den, Four.den]

theorem tracePass_iff (p : Rect) (f : Q) :
    tracePass p f = true ↔ Four.tracePass p f.val := by
  simp [tracePass, traceCap, Four.tracePass, Four.traceCap]

def baseBound (x : Q) : Q := min (3 / 5) (x * up (13 / 7))

@[simp] theorem val_baseBound (x : Q) : (baseBound x).val = Four.baseBound x.val := by
  simp [baseBound, Four.baseBound]

def shiftPass (r τ u z : Q) : Bool :=
  let b := 1 / (1 - r)
  let q := b * (τ - b)
  let j := r.plus 2 - u * q
  let γ := max 0 (min (min 1 (2 - τ / q)) ((eta 3).plus 1 * j))
  let a := 4 - γ.scale 2
  r.positive && r.lt 1 && τ.le (q.scale 2) && (τ.scale 2).le (a * q) &&
    (6 - a * j - γ.sq / (eta 3).plus 1 - u.scale 2 * τ - K 3 * z).positive

def cornerPass (r τ u h : Q) : Bool :=
  let b := 1 / (1 - r)
  let a := 1 / h
  r.positive && r.lt 1 && Q.lt 1 (u * a * b * (τ - a - b))

theorem shiftPass_iff (r τ u z : Q) :
    shiftPass r τ u z = true ↔ Four.shiftPass r.val τ.val u.val z.val := by
  simp [shiftPass, Four.shiftPass, Four.gamma, and_assoc, ge_iff_le]

theorem cornerPass_iff (r τ u h : Q) :
    cornerPass r τ u h = true ↔ Four.cornerPass r.val τ.val u.val h.val := by
  simp [cornerPass, Four.cornerPass, and_assoc]

/-- Value of the supporting plane on the affine line, and slope on that line.
The first component is evaluated at the two endpoints and the midpoint. -/
def tangent (W lam A s c m : Q) : (Q → Q) × Q :=
  let b := ((eta 4).plus 1 * lam).plus 1
  let e := (eta 4).plus 1
  let g := lam.plus 2 * c.sq - b.scale 4 * m * c + e.scale 4 * b * m.sq - K 4 * W
  let dEll := (lam.plus 2).scale 2 * c - b.scale 4 * m
  let dT := e.scale 8 * b * m - b.scale 4 * c
  (fun t => g + dEll * (A + s * t - c) + dT * (t - m), dEll * s + dT)

@[simp] theorem val_tangent (W lam A s c m t : Q) :
    ((tangent W lam A s c m).1 t).val =
      FourPlane.G₀ W.val lam.val A.val s.val c.val m.val t.val := by
  simp [tangent, FourPlane.G₀, FourPlane.plane, FourPlane.g, FourPlane.dEll, FourPlane.dT,
    FourPlane.B₁]

@[simp] theorem val_tangent_slope (W lam A s c m : Q) :
    (tangent W lam A s c m).2.val =
      FourPlane.dEll lam.val c.val m.val * s.val + FourPlane.dT lam.val c.val m.val := by
  simp [tangent, FourPlane.dEll, FourPlane.dT, FourPlane.B₁]

def center (lam A s m : Q) : Q :=
  let b := ((eta 4).plus 1 * lam).plus 1
  max (A + s * m) (b.scale 2 * m / lam.plus 2)

def gamma (W z lam A s c m : Q) : Q :=
  let g := (tangent W lam A s c m).1 m
  max 0 (min 1 ((eta 3).plus 1 *
    (3 - (1 - m) / z.plus 1 * (((A + s * m).scale 2).plus 3 + g / 2))))

@[simp] theorem val_center (lam A s m : Q) :
    (center lam A s m).val = FourPlane.center lam.val A.val s.val m.val := by
  simp [center, FourPlane.center, FourPlane.B₁]

@[simp] theorem val_gamma (W z lam A s c m : Q) :
    (gamma W z lam A s c m).val =
      FourPlane.gamma W.val z.val lam.val A.val s.val c.val m.val := by
  simp [gamma, FourPlane.gamma]

def planePass (W z lo hi lam A s : Q) : Bool :=
  let m := (lo + hi) / 2
  let c := center lam A s m
  let γ := gamma W z lam A s c m
  let a := 6 - γ.scale 4
  let b := 2 - γ
  let G := tangent W lam A s c m
  let β := a * s + b * G.2
  let err := max 0 (-β) * (hi - lo).sq / 4
  let f := fun t : Q =>
    let v := a * (A + s * t) + b * G.1 t
    (1 - t) * v - (1 - γ).scale 6 * (t + z) - z.plus 1 * (γ.sq / (eta 3).plus 1 + K 3 * z)
  err.lt (f lo) && err.lt (f hi)

theorem planePass_iff (W z lo hi lam A s : Q) :
    planePass W z lo hi lam A s = true ↔
      FourPlane.planePass W.val z.val lo.val hi.val lam.val A.val s.val := by
  simp [planePass, FourPlane.planePass, FourPlane.dip, FourPlane.beta, FourPlane.L,
    FourPlane.fourend]

end FourFast
end Segments
