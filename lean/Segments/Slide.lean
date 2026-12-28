-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.SlideNormalize

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set MeasureTheory Filter Topology
namespace Segments
namespace Slide


/-- The planar base case of Theorem 1.1, for arbitrary generator count.
A maximizing list may contain zero entries or repeated directions. -/
theorem planar_base {m : ℕ} (a : Fin m → Vec 2)
    (ha : Submodule.span ℝ (Set.range a) = ⊤)
    (hmax : ∀ d : Fin m → Vec 2, Submodule.span ℝ (Set.range d) = ⊤ →
      iso (zonotope d) ≤ iso (zonotope a)) :
    Parallelepiped (zonotope a) := by
  obtain ⟨A,p,q,hp,hq,hp₁,hq₁,hA⟩ := normalize a ha
  have hi : (interior (A '' zonotope a)).Nonempty := by
    let e := A.toContinuousLinearEquiv.toHomeomorph
    change (interior (e '' zonotope a)).Nonempty
    rw [← e.image_interior]
    exact (Zono.full ha).image e
  have hmax' : ∀ d : Fin m → Plane, Submodule.span ℝ (range d) = ⊤ →
      iso (zonotope d) ≤ iso (A '' zonotope a) := by
    rw [Zono.iso_linear A (Zono.compact a)]
    exact hmax
  obtain ⟨B,hB⟩ := normalized_max hp hq hp₁ hq₁ hA hi hmax'
  refine ⟨B.trans A.symm, ?_⟩
  calc
    zonotope a = A.symm '' (A '' zonotope a) := by simp [Set.image_image]
    _ = A.symm '' (B '' cube 2) := by rw [hB]
    _ = (B.trans A.symm) '' cube 2 := by rw [Set.image_image]; rfl

end Slide
end Segments
