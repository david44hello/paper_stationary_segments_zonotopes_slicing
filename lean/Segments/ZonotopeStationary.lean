-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs
public import Segments.ZonotopeMoments
public import Segments.ZonotopeAttain

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
namespace Segments

namespace Zono
variable {n m : ℕ} {V : Set (Vec n)} {e : Vec n} {b : ℝ}

theorem iso_differentiable (hk : IsCompact V) (hv : Convex ℝ V) (hb : 0 < b)
    (hp : volume.real (addSegment V e b) ≠ 0) :
    DifferentiableAt ℝ (fun t => iso (addSegment V e t)) b := by
  have hl : 0 < b + 1 := by linarith
  have hn : Icc 0 (b+1) ∈ 𝓝 b := Icc_mem_nhds hb (by linarith)
  have hd : DifferentiableAt ℝ (fun t => volume.real (addSegment V e t)) b := by
    obtain ⟨u,v,h⟩ := volume_affine hk hv e hl
    exact (show DifferentiableAt ℝ (fun t => u + v*t) b by fun_prop).congr_of_eventuallyEq
      (Eventually.mono hn fun t ht => h t ht)
  have hc (i j : Fin n) : DifferentiableAt ℝ (fun t => cov (addSegment V e t) i j) b := by
    obtain ⟨A,B,C,D,h⟩ := moment_cubic hk hv e i j hl
    have hm : DifferentiableAt ℝ (fun t => ∫ x in addSegment V e t, x i * x j) b :=
      (show DifferentiableAt ℝ (fun t => A + B * t + C * t^2 + D * t^3) b by
        fun_prop).congr_of_eventuallyEq (Eventually.mono hn fun t ht => h t ht)
    exact hm.div hd hp
  have hdet : DifferentiableAt ℝ (fun t => (cov (addSegment V e t)).det) b := by
    simp only [Matrix.det_apply']
    apply DifferentiableAt.fun_sum
    intro σ _
    apply DifferentiableAt.const_mul
    exact DifferentiableAt.fun_finsetProd fun i _ => hc (σ i) i
  exact (hdet.const_mul (12 ^ n)).div (hd.pow 2) (pow_ne_zero 2 hp)

private theorem span_update {a : Fin m → Vec n} (ha : Submodule.span ℝ (range a) = ⊤)
    {i : Fin m} (he : a i = b • e) {t : ℝ} (ht : 0 < t) :
    Submodule.span ℝ (range (Function.update a i (t • e))) = ⊤ := by
  apply top_unique
  rw [← ha]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  by_cases hj : j = i
  · subst j
    rw [he]
    apply Submodule.smul_mem
    have hm : t • e ∈ Submodule.span ℝ (range (Function.update a i (t • e))) :=
      Submodule.subset_span ⟨i, Function.update_self _ _ _⟩
    simpa [inv_smul_smul₀ ht.ne'] using Submodule.smul_mem _ t⁻¹ hm
  · exact Submodule.subset_span ⟨j, Function.update_of_ne hj _ _⟩

theorem stationary {a : Fin (m+1) → Vec n} (ha : Submodule.span ℝ (range a) = ⊤)
    (hmax : Maximizes a) {i : Fin (m+1)} (he : a i = b • e) (hb : 0 < b) :
    HasDerivAt (fun t => iso (addSegment (zonotope (a ∘ i.succAbove)) e t)) 0 b := by
  let S := zonotope (a ∘ i.succAbove)
  have hk : zonotope a = addSegment S e b := by rw [split a i, he, scale _ _ hb]
  have hm : IsLocalMax (fun t => iso (addSegment S e t)) b := by
    filter_upwards [lt_mem_nhds hb] with t ht
    have h := hmax _ (span_update ha he ht)
    have hu : (Function.update a i (t • e)) ∘ i.succAbove = a ∘ i.succAbove := by
      ext
      simp [Fin.succAbove_ne]
    rw [split _ i, hu, Function.update_self, scale _ _ ht, hk] at h
    exact h
  have hp := (vol_pos ha).ne'
  rw [hk] at hp
  have hd := (iso_differentiable (compact _) (convex _) hb hp).hasDerivAt
  rw [hm.deriv_eq_zero] at hd
  exact hd

end Zono

end Segments
