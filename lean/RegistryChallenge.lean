-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

/-- A full dimensional, origin-symmetric convex body. -/
structure Body (K : Set (Vec n)) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  symm : ∀ x, x ∈ K ↔ -x ∈ K
  full : (interior K).Nonempty

def avg (K : Set (Vec n)) (f : Vec n → ℝ) : ℝ :=
  (∫ x in K, f x) / volume.real K

/-- Second moments, equal to covariance for origin-symmetric bodies. -/
def cov (K : Set (Vec n)) : Mat n :=
  Matrix.of fun i j => avg K (fun x => x i * x j)

def variance (K : Set (Vec n)) (f : Vec n → ℝ) : ℝ :=
  avg K (fun x => f x ^ 2) - (avg K f) ^ 2

def quad (N : Mat n) (x : Vec n) : ℝ := dotProduct x (N.mulVec x)
def normSq (x : Vec n) : ℝ := dotProduct x x
/-- In dimension n use 12ⁿ times the covariance determinant divided by squared volume on full-dimensional origin-symmetric bodies. -/
def iso (K : Set (Vec n)) : ℝ :=
  12 ^ n * (cov K).det / volume.real K ^ 2

def cube (n : ℕ) : Set (Vec n) := Icc (fun _ => -1) (fun _ => 1)

def Parallelepiped (K : Set (Vec n)) : Prop :=
  ∃ A : Vec n ≃ₗ[ℝ] Vec n, K = A '' cube n

def zonotope {m : ℕ} (a : Fin m → Vec n) : Set (Vec n) :=
  (fun c : Vec m => ∑ i, c i • a i) '' cube m

def addSegment (V : Set (Vec n)) (e : Vec n) (b : ℝ) : Set (Vec n) :=
  {x | ∃ v ∈ V, ∃ t ∈ Icc (-b) b, x = v + t • e}

/-- For nonzero e the rows give orthonormal coordinates for the
orthogonal projection onto the perpendicular complement of e. -/
def Projection {h : ℕ} (e : Vec (h + 1)) (B : Matrix (Fin h) (Fin (h+1)) ℝ) : Prop :=
  B.mulVec e = 0 ∧ B * B.transpose = 1

def Prism (K : Set (Vec n)) (e : Vec n) : Prop :=
  ∃ (S : Set (Vec n)) (l : Vec n →ₗ[ℝ] ℝ) (b : ℝ),
    IsCompact S ∧ Convex ℝ S ∧ l e = 1 ∧ (∀ x ∈ S, l x = 0) ∧
    0 < b ∧ K = addSegment S e b

abbrev Plane := Vec 2

def UnitDir (u : Plane) : Prop := normSq u = 1

def Frame (u v : Plane) : Prop := UnitDir u ∧ UnitDir v ∧ dotProduct u v = 0

/-- For Frame u v and r > 0 this is the centered square with semidiagonals r u and r v. -/
def Diamond (u v : Plane) (r : ℝ) : Set Plane :=
  {x | |dotProduct u x| + |dotProduct v x| ≤ r}

def Square (K : Set Plane) : Prop :=
  ∃ (u v : Plane) (r : ℝ), Frame u v ∧ 0 < r ∧ K = Diamond u v r

def Aligned (K : Set Plane) (N : Mat 2) : Prop :=
  ∃ (u v : Plane) (r a b : ℝ), Frame u v ∧ 0 < r ∧ K = Diamond u v r ∧
    N.mulVec u = a • u ∧ N.mulVec v = b • v

def mixed (K : Set Plane) (u : Plane) : ℝ :=
  avg K (fun x => (dotProduct u x)^2 * normSq x)

def fourth (K : Set Plane) (u : Plane) : ℝ :=
  avg K (fun x => (dotProduct u x)^4)

def PlanarMixed : Prop :=
  ∀ K : Set Plane, Body K → cov K = 1 → ∀ u : Plane, UnitDir u →
    mixed K u ≤ 14 / 5 ∧ (mixed K u = 14 / 5 ↔ Square K)

def PlanarVariance : Prop :=
  ∀ K : Set Plane, Body K → cov K = 1 → ∀ N : Mat 2, N.IsSymm →
    variance K (quad N) ≤ 2 * (N * N).trace - 3 / 5 * N.trace ^ 2 ∧
    (N ≠ 0 → (variance K (quad N) = 2 * (N * N).trace - 3 / 5 * N.trace ^ 2 ↔ Aligned K N))

def Marginal : Prop :=
  ∀ K : Set Plane, Body K → cov K = 1 → ∀ u : Plane, UnitDir u →
    ∀ T : ℝ, IsGreatest (dotProduct u '' K) T →
    3 ≤ T^2 ∧ T^2 ≤ 6 ∧ 9 / 5 ≤ fourth K u ∧
    fourth K u ≤ 12 / 5 - (6 - T^2)^2 / 15 ∧
    (fourth K u = 12 / 5 → ∃ (v : Plane) (r : ℝ), Frame u v ∧ 0 < r ∧ K = Diamond u v r)

def StationaryComparison : Prop :=
  ∀ {h : ℕ}, 2 ≤ h → ∀ (V : Set (Vec (h + 1))) (e : Vec (h + 1)) (b : ℝ),
    IsCompact V → Convex ℝ V → (∀ x, x ∈ V ↔ -x ∈ V) → normSq e = 1 → 0 < b →
    (interior (addSegment V e b)).Nonempty →
    HasDerivAt (fun t => iso (addSegment V e t)) 0 b →
    volume.real V ≤ 6 / ((h : ℝ) + 7) * volume.real (addSegment V e b) →
    ∀ B : Matrix (Fin h) (Fin (h+1)) ℝ, Projection e B →
      let K := addSegment V e b
      let Q := B.mulVec '' K
      (Prism K e → iso K = iso Q) ∧ (¬ Prism K e → iso K < iso Q)

def SharpZonotope : Prop :=
  ∀ {n m : ℕ}, 1 ≤ n → m ≤ n + 6 → ∀ a : Fin m → Vec n,
    Submodule.span ℝ (range a) = ⊤ →
    iso (zonotope a) ≤ 1 ∧ (iso (zonotope a) = 1 ↔ Parallelepiped (zonotope a))

namespace Published

/-- Theorem 1.1 of Goel, *The sharp slicing conjecture for symmetric convex bodies
and its entropy form stand or fall together, equality cases included*, version 2,
doi:10.5281/zenodo.25677927. Here f denotes the upper semicontinuous representative.
Evenness makes the second moments the covariance entries. -/
def VarianceBound : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ f : Vec n → ℝ,
    (∀ x, 0 ≤ f x) → UpperSemicontinuous f → (∀ x, f (-x) = f x) →
    ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x)) →
    (∫ x, f x) = 1 →
    (∀ i j, (∫ x, x i * x j * f x) = if i = j then (1 : ℝ) else 0) →
    ∀ N : Mat n, N.IsSymm →
    (∫ x, (quad N x - ∫ y, quad N y * f y)^2 * f x) ≤ (549/100) * (N*N).trace

end Published

/-- Theorem 1.1. Assume Published.VarianceBound. In dimension n ≥ 1 take at
most n + 6 vectors spanning the space. The origin-centered zonotope generated
by them satisfies the cube bound, with equality precisely for parallelepipeds. -/
theorem theorem_1_1 (hp : Published.VarianceBound) : SharpZonotope := by
  sorry

/-- Theorem 1.2. Assume Published.VarianceBound. In dimension n ≥ 3 add a centered segment in a unit direction to an origin-symmetric compact convex set V.
Assume the sum K has interior, its normalized determinant is stationary at positive half-length b, and V has at most 6/(n + 6) of the volume of K.
Then orthogonal projection along the segment preserves the determinant for prisms along that direction and strictly increases it otherwise. -/
theorem theorem_1_2 (hp : Published.VarianceBound) : StationaryComparison := by
  sorry

/-- Theorem 1.3. For the uniform law on an origin-symmetric planar convex body with identity covariance, the variance bound holds for every symmetric matrix. For a nonzero matrix equality characterizes squares with the stated alignment. -/
theorem theorem_1_3 : PlanarVariance := by
  sorry

/-- Theorem 1.3. For the uniform law on an origin-symmetric planar convex body with identity covariance, the squared norm has variance at most 8/5, with equality precisely for squares. -/
theorem radial_variance (K : Set Plane) (hK : Body K) (hi : cov K = 1) :
    variance K normSq ≤ 8/5 ∧ (variance K normSq = 8/5 ↔ Square K) := by
  sorry

/-- Theorem 1.4. For the uniform law on an origin-symmetric planar convex body with identity covariance, the mixed moment in any unit direction is at most 14/5, with equality precisely for squares. -/
theorem theorem_1_4 : PlanarMixed := by
  sorry

end Segments
