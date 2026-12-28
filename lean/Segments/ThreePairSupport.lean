-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Radial

@[expose] public section
noncomputable section
namespace Segments
namespace ThreePair

set_option autoImplicit false
open Set MeasureTheory

open Chord Chord.Stats Chord.Forward Filter Topology
variable {Q : Set (Vec 2)} {m r : Vec 2 → ℝ} {b c δ : ℝ}

/-- Every symmetric system of chords admits a supporting shear at its center.
The hypograph has interior even if the endpoints jump on the boundary. -/
theorem support (hd : Data Q m r b) :
    ∃ l : Vec 2 →ₗ[ℝ] ℝ, ∀ x ∈ Q, |m x - l x| ≤ r 0 - r x := by
  obtain ⟨y, hy⟩ := hd.body.full
  have hy' := interior_subset hy
  have h0 : (0 : Vec 2) ∈ Q := by
    simpa only [midpoint_neg_self] using hd.body.convex.midpoint_mem
      ((hd.body.symm _).mp hy') hy'
  have hm0 : m 0 = 0 := by
    have h := hd.odd 0 h0
    rw [neg_zero] at h
    linarith
  let S := {z : Vec 2 × ℝ | z.1 ∈ Q ∧ z.2 ≤ r z.1 + m z.1}
  have hc : Convex ℝ S := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩ ⟨z,v⟩ ⟨hz,hv⟩ a d ha hd' had
    exact ⟨hd.body.convex hx hz ha hd' had, (add_le_add
      (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hd')).trans
      (hd.plus.2 hx hz ha hd' had)⟩
  have hi : (interior S).Nonempty := by
    obtain ⟨C,hC⟩ := hd.bounded
    have hs : interior Q ×ˢ Iio (-2*C) ⊆ S := by
      rintro ⟨x,t⟩ ⟨hx,ht⟩
      have hx' := interior_subset hx
      obtain ⟨hm,hr⟩ := hC x hx'
      refine ⟨hx', ?_⟩
      change t < -2*C at ht
      change t ≤ r x + m x
      linarith [(abs_le.mp hm).1,(abs_le.mp hr).1]
    exact (hd.body.full.prod nonempty_Iio).mono
      (interior_maximal hs (isOpen_interior.prod isOpen_Iio))
  have ho : ((0 : Vec 2), r 0) ∉ interior S := by
    intro hz
    have ht : Tendsto (fun t : ℝ => ((0 : Vec 2), t)) (𝓝[>] (r 0)) (𝓝 (0, r 0)) :=
      (show Continuous (fun t : ℝ => ((0 : Vec 2), t)) by fun_prop).continuousAt.mono_left
        nhdsWithin_le_nhds
    obtain ⟨t, hlt, -, ht'⟩ := ((show ∀ᶠ t in 𝓝[>] (r 0), r 0 < t from self_mem_nhdsWithin).and
      (ht.eventually (mem_interior_iff_mem_nhds.mp hz))).exists
    exact (not_le.mpr hlt) (by simpa [hm0] using ht')
  obtain ⟨f, hf, hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point hc ho hi
  let a := f (0, 1)
  have hsplit (x : Vec 2) (t : ℝ) : f (x,t) = f (x,0) + t*a := by
    rw [show (x,t) = (x,(0:ℝ)) + t • ((0 : Vec 2), (1:ℝ)) by simp, map_add, map_smul]
    rfl
  have hbase (t : ℝ) : f (0,t) = t*a := by
    rw [hsplit, show ((0 : Vec 2),(0 : ℝ)) = 0 by rfl, map_zero, zero_add]
  have he (x : Vec 2) (hx : x ∈ Q) :
      f (x,0) + (r x + m x)*a ≤ r 0*a := by
    rw [← hsplit, ← hbase]
    exact hmax _ ⟨hx,le_rfl⟩
  have ha : 0 < a := by
    have hv := hmax (0,r 0 - 1) ⟨h0, by simp [hm0]⟩
    rw [hbase, hbase] at hv
    have hnn : 0 ≤ a := by linarith
    refine hnn.lt_of_ne ?_
    intro ha
    have hz (x : Vec 2) (hx : x ∈ Q) : f (x,0) = 0 := by
      have h1 := he x hx
      have h2 := he (-x) ((hd.body.symm _).mp hx)
      rw [show (-x,(0:ℝ)) = -(x,(0:ℝ)) by simp, map_neg] at h2
      simp only [← ha, mul_zero, add_zero] at h1 h2
      linarith
    apply hf
    apply ContinuousLinearMap.ext
    rintro ⟨x,t⟩
    have ht : Tendsto (fun d : ℝ => y + d • x) (𝓝[>] 0) (𝓝 y) := by
      simpa using (show Continuous (fun d : ℝ => y + d • x) by fun_prop).continuousAt
        (x := 0) |>.continuousWithinAt (s := Ioi 0) |>.tendsto
    obtain ⟨d, hpos, hd'⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
      (ht.eventually (mem_interior_iff_mem_nhds.mp hy))).exists
    have he' := hz _ hd'
    rw [show (y + d • x,(0:ℝ)) = (y,(0:ℝ)) + d • (x,(0:ℝ)) by simp,
      map_add, map_smul, hz y hy', zero_add, smul_eq_mul] at he'
    have hn : d ≠ 0 := ne_of_gt hpos
    rw [hsplit, (mul_eq_zero.mp he').resolve_left hn, ← ha, mul_zero, zero_add]
    rfl
  let l : Vec 2 →ₗ[ℝ] ℝ := (-a⁻¹) • (f.toLinearMap.comp (LinearMap.inl ℝ (Vec 2) ℝ))
  have hu (x : Vec 2) (hx : x ∈ Q) : m x - l x ≤ r 0 - r x := by
    change m x - -a⁻¹ * f (x,0) ≤ _
    field_simp
    linarith only [he x hx]
  refine ⟨l, fun x hx => abs_le.mpr ⟨?_, hu x hx⟩⟩
  have hv := hu (-x) ((hd.body.symm _).mp hx)
  rw [map_neg, hd.odd _ hx, hd.even _ hx] at hv
  linarith

end ThreePair
end Segments

