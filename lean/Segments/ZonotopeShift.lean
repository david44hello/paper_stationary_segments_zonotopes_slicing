-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
namespace Segments

namespace Zono
variable {n : ℕ} {V : Set (Vec n)}

theorem compact_segment (hc : IsCompact V) (e : Vec n) (b : ℝ) :
    IsCompact (addSegment V e b) := by
  have h : addSegment V e b =
      (fun p : Vec n × ℝ => p.1 + p.2 • e) '' (V ×ˢ Icc (-b) b) := by
    ext x
    simp [addSegment, and_assoc, eq_comm]
  rw [h]
  exact (hc.prod isCompact_Icc).image (by fun_prop)

private def shift (V : Set (Vec n)) (e : Vec n) (a t : ℝ) :=
  (· + t • e) '' addSegment V e a

private theorem mem_shift {e x : Vec n} {a t : ℝ} :
    x ∈ shift V e a t ↔ ∃ v ∈ V, ∃ r ∈ Icc (t-a) (t+a), x = v + r • e := by
  constructor
  · rintro ⟨_, ⟨v, hv, r, ⟨hr,hr'⟩, rfl⟩, rfl⟩
    refine ⟨v, hv, r+t, ⟨by linarith, by linarith⟩, ?_⟩
    dsimp only
    rw [add_smul, add_assoc]
  · rintro ⟨v, hv, r, ⟨hr,hr'⟩, rfl⟩
    refine ⟨_, ⟨v, hv, r-t, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
    dsimp only
    rw [add_assoc, ← add_smul, sub_add_cancel]

private theorem union_shift (V : Set (Vec n)) (e : Vec n) {b c : ℝ}
    (hc : 0 ≤ c) (hbc : c ≤ b) :
    shift V e ((b+c)/2) ((b-c)/2) ∪ shift V e ((b+c)/2) (-((b-c)/2)) =
      addSegment V e b := by
  ext x
  rw [Set.mem_union, mem_shift, mem_shift]
  constructor
  · rintro (⟨v,hv,r,⟨hr,hr'⟩,hx⟩ | ⟨v,hv,r,⟨hr,hr'⟩,hx⟩) <;>
      exact ⟨v,hv,r,⟨by linarith, by linarith⟩,hx⟩
  · rintro ⟨v,hv,r,⟨hr,hr'⟩,hx⟩
    rcases le_total 0 r with h | h
    · exact Or.inl ⟨v,hv,r,⟨by linarith, by linarith⟩,hx⟩
    · exact Or.inr ⟨v,hv,r,⟨by linarith, by linarith⟩,hx⟩

private theorem inter_shift (hv : Convex ℝ V) (e : Vec n) {b c : ℝ}
    (hc : 0 ≤ c) (hbc : c ≤ b) :
    shift V e ((b+c)/2) ((b-c)/2) ∩ shift V e ((b+c)/2) (-((b-c)/2)) =
      addSegment V e c := by
  ext x
  rw [Set.mem_inter_iff, mem_shift, mem_shift]
  constructor
  · rintro ⟨⟨v,hv',r,⟨hr,_⟩,hx⟩, ⟨w,hw,s,⟨_,hs⟩,hy⟩⟩
    by_cases h : r ≤ c
    · exact ⟨v,hv',r,⟨by linarith,h⟩,hx⟩
    by_cases h' : -c ≤ s
    · exact ⟨w,hw,s,⟨h',by linarith⟩,hy⟩
    have hp : 0 < r-s := by linarith
    have H := hv hv' hw (div_nonneg (show 0 ≤ -s by linarith) hp.le)
      (div_nonneg (show 0 ≤ r by linarith) hp.le) (by field_simp; ring)
    have heq : (-s / (r-s)) • v + (r / (r-s)) • w = x := by
      rw [show v = x - r • e by rw [hx, add_sub_cancel_right],
        show w = x - s • e by rw [hy, add_sub_cancel_right]]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    rw [heq] at H
    exact ⟨x,H,0,⟨by linarith,hc⟩,by simp⟩
  · rintro ⟨v,hv',r,⟨hr,hr'⟩,hx⟩
    constructor <;> exact ⟨v,hv',r,⟨by linarith, by linarith⟩,hx⟩

private theorem integral_union_inter {S T : Set (Vec n)} (hS : IsCompact S) (hT : IsCompact T)
    {f : Vec n → ℝ} (hf : Continuous f) :
    (∫ x in S ∪ T, f x) + (∫ x in S ∩ T, f x) = (∫ x in S, f x) + ∫ x in T, f x := by
  have hi : IntegrableOn f S volume := hf.continuousOn.integrableOn_compact hS
  have hj : IntegrableOn f T volume := hf.continuousOn.integrableOn_compact hT
  have hdis : Disjoint (S \ (S ∩ T)) T := by rw [Set.disjoint_left]; grind
  have he : S ∪ T = (S \ (S ∩ T)) ∪ T := by ext; simp
  rw [he, setIntegral_union hdis hT.measurableSet (hi.mono_set Set.sdiff_subset) hj,
    setIntegral_sdiff (hS.measurableSet.inter hT.measurableSet) hi Set.inter_subset_left]
  ring

/-- The two translates at the midpoint give the upper and lower sets by
union and intersection. This works even if the initial set is flat. -/
theorem shift_identity (hk : IsCompact V) (hv : Convex ℝ V) (e : Vec n)
    {b c : ℝ} (hc : 0 ≤ c) (hbc : c ≤ b) {f : Vec n → ℝ} (hf : Continuous f) :
    (∫ x in addSegment V e b, f x) + (∫ x in addSegment V e c, f x) =
    ∫ x in addSegment V e ((b+c)/2), f (x + ((b-c)/2) • e) + f (x + (-((b-c)/2)) • e) := by
  let K := addSegment V e ((b+c)/2)
  have hK : IsCompact K := compact_segment hk _ _
  have ht (t : ℝ) : IsCompact (shift V e ((b+c)/2) t) :=
    hK.image (continuous_id.add continuous_const)
  have he (t : ℝ) : (∫ x in shift V e ((b+c)/2) t, f x) =
      ∫ x in K, f (x + t • e) :=
    (measurePreserving_add_right volume (t • e)).setIntegral_image_emb
      (MeasurableEquiv.addRight (t • e)).measurableEmbedding f K
  have hi (t : ℝ) : IntegrableOn (fun x => f (x + t • e)) K volume :=
    (hf.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact hK
  rw [← union_shift V e hc hbc, ← inter_shift hv e hc hbc,
    integral_union_inter (ht _) (ht _) hf, he, he, integral_add (hi _) (hi _)]

end Zono

end Segments
