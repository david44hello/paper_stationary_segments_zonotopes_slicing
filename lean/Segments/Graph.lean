-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Frame
public import Segments.Uniform

@[expose] public section
noncomputable section

namespace Segments
open Set Filter Topology

set_option autoImplicit false

/-! Appendix A, normalization of the planar body (lines 1696–1707).
First rescale the horizontal coordinate, then shear along the vertical axis.
The two extreme chords will have the same upper endpoint height. -/

namespace Graph

variable {K : Set Plane} {u : Plane}

private lemma plane_ext {p q : Plane} (h₀ : p 0 = q 0) (h₁ : p 1 = q 1) : p = q :=
  funext (Fin.forall_fin_two.mpr ⟨h₀, h₁⟩)

/-- Every ray starts in the body, since the origin is the midpoint of an
interior point and its reflection. -/
private lemma ray (hK : Body K) (w : Plane) : ∃ t : ℝ, 0 < t ∧ t • w ∈ K := by
  obtain ⟨p, hp⟩ := hK.full
  have hzero : (0 : Plane) ∈ interior K := by
    have h := hK.convex.combo_interior_self_mem_interior hp
      ((hK.symm p).mp (interior_subset hp))
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa using h
  have ht : Tendsto (fun t : ℝ => t • w) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => t • w) := by fun_prop
    simpa only [ContinuousWithinAt, zero_smul] using
      h.continuousWithinAt (x := 0) (s := Ioi 0)
  exact (eventually_mem_nhdsWithin.and
    (ht.eventually (mem_interior_iff_mem_nhds.mp hzero))).exists

private lemma frame_exists (hu : UnitDir u) : ∃ v, Frame u v := by
  refine ⟨![-u 1, u 0], hu, ?_, ?_⟩
  · simp [UnitDir, normSq, dotProduct, Fin.sum_univ_two] at hu ⊢
    linarith
  · simp [dotProduct, Fin.sum_univ_two]
    ring

/-- Rescale only the first row of an orthonormal frame. -/
private lemma scaled_frame {v : Plane} (h : Frame u v) {c : ℝ} (hc : 0 < c) :
    ∃ B : Plane ≃ₗ[ℝ] Plane, ∀ x, B x 0 = c * dotProduct u x := by
  let L : Plane →ₗ[ℝ] Plane := {
    toFun := fun x => ![c * dotProduct u x, dotProduct v x]
    map_add' := by
      intro x y
      apply plane_ext <;> simp [dotProduct_add, mul_add]
    map_smul' := by
      intro a x
      apply plane_ext <;> simp [dotProduct_smul, mul_left_comm] }
  have hinj : Function.Injective L := by
    intro x y hxy
    have h₀ : c * dotProduct u x = c * dotProduct u y := congrFun hxy 0
    have h₁ : dotProduct v x = dotProduct v y := congrFun hxy 1
    refine (PlanarVariance.expand h x).trans ?_
    rw [mul_left_cancel₀ hc.ne' h₀, h₁]
    exact (PlanarVariance.expand h y).symm
  exact ⟨LinearEquiv.ofBijective L ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩,
    fun _ => rfl⟩

private lemma horizontal (hK : Body K) (hu : UnitDir u) :
    ∃ (B : Plane ≃ₗ[ℝ] Plane) (c : ℝ), 0 < c ∧
      (∀ x, B x 0 = c * dotProduct u x) ∧
      IsGreatest ((fun p : Plane => p 0) '' (B '' K)) 1 := by
  have hcont : Continuous (dotProduct u) := by
    unfold dotProduct
    fun_prop
  obtain ⟨p, hp, hmax⟩ := hK.compact.exists_isMaxOn
    (hK.full.mono interior_subset) hcont.continuousOn
  have hpos : 0 < dotProduct u p := by
    obtain ⟨t, ht, htu⟩ := ray hK u
    refine lt_of_lt_of_le ?_ (hmax htu)
    rwa [dotProduct_smul, show dotProduct u u = 1 from hu, smul_eq_mul, mul_one]
  obtain ⟨v, hv⟩ := frame_exists hu
  obtain ⟨B, hB⟩ := scaled_frame hv (inv_pos.mpr hpos)
  refine ⟨B, _, inv_pos.mpr hpos, hB, ?_, ?_⟩
  · exact ⟨B p, mem_image_of_mem _ hp, (hB p).trans (inv_mul_cancel₀ hpos.ne')⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change B x 0 ≤ 1
    rw [hB, inv_mul_le_iff₀ hpos, mul_one]
    exact hmax hx

/-- Subtract the ordinate of the line through the two extreme chord midpoints. -/
private def shear (m : ℝ) : Plane ≃ₗ[ℝ] Plane where
  toFun p := ![p 0, p 1 - m * p 0]
  invFun p := ![p 0, p 1 + m * p 0]
  map_add' p q := by
    apply plane_ext <;> simp [mul_add]
    ring
  map_smul' a p := by
    apply plane_ext <;> simp [mul_sub, mul_left_comm]
  left_inv p := plane_ext rfl (sub_add_cancel _ _)
  right_inv p := plane_ext rfl (add_sub_cancel_right _ _)

private lemma neg_mem {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : -x ∈ Icc (-1 : ℝ) 1 :=
  ⟨neg_le_neg hx.2, neg_le.mp hx.1⟩

private lemma reflect (hK : Body K) {x y : ℝ} (hp : ![x,y] ∈ K) :
    ![-x,-y] ∈ K := by
  rw [show ![-x,-y] = -(![x,y] : Plane) from plane_ext rfl rfl]
  exact (hK.symm _).mp hp

private def Roof (K : Set Plane) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (-1 : ℝ) 1, IsGreatest {y | ![x,y] ∈ K} (f x)

private lemma exists_roof (hK : Body K)
    (hs : IsGreatest ((fun p : Plane => p 0) '' K) 1) : ∃ f, Roof K f := by
  have hc : Convex ℝ ((fun p : Plane => p 0) '' K) :=
    hK.convex.linear_image (LinearMap.proj 0)
  have hneg : (-1 : ℝ) ∈ (fun p : Plane => p 0) '' K := by
    obtain ⟨p, hp, he⟩ := hs.1
    exact ⟨-p, (hK.symm p).mp hp, congrArg Neg.neg he⟩
  have hall (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
      ∃ y, IsGreatest {z | ![x,z] ∈ K} y := by
    obtain ⟨p, hp, he⟩ := hc.ordConnected.out hneg hs.1 hx
    have hcx := hK.compact.inter_right
      (isClosed_eq (continuous_apply 0) (continuous_const (y := x)))
    obtain ⟨q, ⟨hq, hqx⟩, hmax⟩ := hcx.exists_isMaxOn
      ⟨p, hp, he⟩ (continuous_apply 1).continuousOn
    have heq : ![x, q 1] = q := plane_ext (Eq.symm hqx) rfl
    refine ⟨q 1, show ![x, q 1] ∈ K by rwa [heq], ?_⟩
    intro z hz
    exact hmax (a := ![x,z]) ⟨hz, rfl⟩
  choose! f hf using hall
  exact ⟨f, hf⟩

variable {f : ℝ → ℝ}

/-- At the right support line the endpoints are `f 1` and `-f (-1)`.
Removing their midpoint also centers the opposite chord. -/
private lemma Roof.center (hf : Roof K f) :
    ∃ (m : ℝ) (g : ℝ → ℝ), Roof (shear m '' K) g ∧ g (-1) = g 1 := by
  let m := (f 1 - f (-1)) / 2
  refine ⟨m, fun x => f x - m * x, ?_, by dsimp [m]; ring⟩
  intro x hx
  have he (y : ℝ) : ![x,y] ∈ shear m '' K ↔ ![x,y + m * x] ∈ K := by
    rw [LinearEquiv.image_eq_preimage_symm]
    rfl
  refine ⟨(he _).mpr ?_, ?_⟩
  · rw [sub_add_cancel]
    exact (hf x hx).1
  · intro y hy
    exact le_sub_iff_add_le.mpr ((hf x hx).2 ((he y).mp hy))

private lemma Roof.concave (hf : Roof K f) (hK : Body K) :
    ConcaveOn ℝ (Icc (-1 : ℝ) 1) f := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  apply (hf _ (convex_Icc _ _ hx hy ha hb hab)).2
  have he : ![a • x + b • y, a • f x + b • f y] =
      a • (![x, f x] : Plane) + b • (![y, f y] : Plane) := plane_ext rfl rfl
  change ![a • x + b • y, a • f x + b • f y] ∈ K
  rw [he]
  exact hK.convex (hf x hx).1 (hf y hy).1 ha hb hab

private lemma Roof.slice (hf : Roof K f) (hK : Body K)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    {y | ![x,y] ∈ K} = Icc (-f (-x)) (f x) := by
  have hbot := hf (-x) (neg_mem hx)
  have hlo : ![x, -f (-x)] ∈ K := by
    simpa only [neg_neg] using reflect hK hbot.1
  have hc : Convex ℝ {y | ![x,y] ∈ K} := by
    intro y hy z hz a b ha hb hab
    have he : ![x, a • y + b • z] =
        a • (![x,y] : Plane) + b • (![x,z] : Plane) := by
      refine plane_ext ?_ rfl
      change x = a • x + b • x
      rw [← add_smul, hab, one_smul]
    change ![x, a • y + b • z] ∈ K
    rw [he]
    exact hK.convex hy hz ha hb hab
  refine Subset.antisymm ?_ (hc.ordConnected.out hlo (hf x hx).1)
  intro y hy
  exact ⟨neg_le.mp (hbot.2 (reflect hK hy)), (hf x hx).2 hy⟩

private lemma Roof.mem_iff (hf : Roof K f) (hK : Body K) (hs : ∀ p ∈ K, p 0 ≤ 1)
    (p : Plane) :
    p ∈ K ↔ p 0 ∈ Icc (-1 : ℝ) 1 ∧ p 1 ∈ Icc (-f (-(p 0))) (f (p 0)) := by
  have hpair : ![p 0, p 1] = p := plane_ext rfl rfl
  constructor
  · intro hp
    have hx : p 0 ∈ Icc (-1 : ℝ) 1 :=
      ⟨neg_le.mp (hs (-p) ((hK.symm p).mp hp)), hs p hp⟩
    refine ⟨hx, ?_⟩
    rw [← hf.slice hK hx, mem_ofPred_eq, hpair]
    exact hp
  · rintro ⟨hx, hy⟩
    rwa [← hf.slice hK hx, mem_ofPred_eq, hpair] at hy

private lemma Roof.pos (hf : Roof K f) (hK : Body K) : 0 < f 0 := by
  obtain ⟨t, ht, hmem⟩ := ray hK ![0, 1]
  refine ht.trans_le ((hf 0 (by simp)).2 ?_)
  have he : ![0,t] = t • (![0,1] : Plane) := by apply plane_ext <;> simp
  rwa [mem_ofPred_eq, he]

private lemma Roof.endpoint_min (hf : Roof K f) (hK : Body K) (he : f (-1) = f 1)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : f 1 ≤ f x := by
  have hs : x ∈ segment ℝ (-1) 1 := by
    rwa [segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
  simpa only [he, min_self] using
    (hf.concave hK).ge_on_segment (by simp) (by simp) hs

private lemma Roof.nonneg (hf : Roof K f) (hK : Body K) (he : f (-1) = f 1)
    (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ f x := by
  have h : f 1 ∈ Icc (-f (-1)) (f 1) := by
    rw [← hf.slice hK (by simp : (1 : ℝ) ∈ Icc (-1 : ℝ) 1)]
    exact (hf 1 (by simp)).1
  exact le_trans (by linarith only [h.1, he] : 0 ≤ f 1) (hf.endpoint_min hK he hx)

/-- Project the compact part of the body at or above the test height.
Its complement gives the strict upper bound in a neighborhood. -/
private lemma Roof.upper (hf : Roof K f) (hK : Body K)
    {x a : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (ha : f x < a) :
    ∀ᶠ z in 𝓝[Icc (-1 : ℝ) 1] x, f z < a := by
  let S := K ∩ {p : Plane | a ≤ p 1}
  have hc : IsCompact S :=
    hK.compact.inter_right (isClosed_le continuous_const (continuous_apply 1))
  have hout : x ∈ ((fun p : Plane => p 0) '' S)ᶜ := by
    rintro ⟨p, ⟨hp, hp₁⟩, rfl⟩
    have he : ![p 0, p 1] = p := plane_ext rfl rfl
    exact ha.not_ge (le_trans hp₁ ((hf _ hx).2 (by rwa [mem_ofPred_eq, he])))
  have hn := (hc.image (continuous_apply 0)).isClosed.isOpen_compl.mem_nhds hout
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with z hz hz'
  exact lt_of_not_ge fun hge => hz' ⟨![z, f z], ⟨(hf z hz).1, hge⟩, rfl⟩

/-- At both endpoints the centered upper boundary achieves its minimum,
so only upper semicontinuity needs compactness. -/
private lemma Roof.continuous (hf : Roof K f) (hK : Body K) (he : f (-1) = f 1) :
    ContinuousOn f (Icc (-1 : ℝ) 1) := by
  intro x hx
  by_cases hi : x ∈ Ioo (-1 : ℝ) 1
  · have hc := (hf.concave hK).continuousOn_interior
    rw [interior_Icc] at hc
    exact (hc.continuousAt (isOpen_Ioo.mem_nhds hi)).continuousWithinAt
  have hx' : f x = f 1 := by
    rcases hx.1.eq_or_lt with h | h
    · rw [← h, he]
    · rw [hx.2.eq_or_lt.resolve_right fun h' => hi ⟨h, h'⟩]
  refine tendsto_order.mpr ⟨?_, fun _ ha => hf.upper hK hx ha⟩
  intro a ha
  rw [hx'] at ha
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact ha.trans_le (hf.endpoint_min hK he hz)

end Graph

/-- Appendix A. In linear coordinates whose first row is a positive multiple
of the prescribed direction, the body lies between a nonnegative concave
graph and its reflection through the origin. -/
theorem graph_normalization {K : Set Plane} (hK : Body K) (u : Plane) (hu : UnitDir u) :
    ∃ (A : Plane ≃ₗ[ℝ] Plane) (c : ℝ) (g : ℝ → ℝ), 0 < c ∧
      (∀ x, A x 0 = c * dotProduct u x) ∧
      ConcaveOn ℝ (Icc (-1 : ℝ) 1) g ∧ ContinuousOn g (Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ g x) ∧ 0 < g 0 ∧
      (∀ p : Plane, p ∈ A '' K ↔
        p 0 ∈ Icc (-1 : ℝ) 1 ∧ p 1 ∈ Icc (-g (-(p 0))) (g (p 0))) := by
  obtain ⟨B, c, hc, hB, hs⟩ := Graph.horizontal hK hu
  have hS := hK.linear_image B
  obtain ⟨f, hf⟩ := Graph.exists_roof hS hs
  obtain ⟨m, g, hg, he⟩ := hf.center
  have hT := hS.linear_image (Graph.shear m)
  refine ⟨B.trans (Graph.shear m), c, g, hc, hB, hg.concave hT, hg.continuous hT he,
    hg.nonneg hT he, hg.pos hT, ?_⟩
  have hb : ∀ p ∈ Graph.shear m '' (B '' K), p 0 ≤ 1 := by
    rintro _ ⟨p, hp, rfl⟩
    change p 0 ≤ 1
    exact hs.2 (mem_image_of_mem _ hp)
  have hmem := hg.mem_iff hT hb
  rw [image_image] at hmem
  exact hmem

end Segments
