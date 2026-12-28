-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.SlideIntegral

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set MeasureTheory Filter Topology
namespace Segments
namespace Slide


variable {m : ℕ}

/-- Add the diamond with vertices (0, ±2) and ±(2, 2t). -/
def caps (R : Set Plane) (t : ℝ) : Set Plane :=
  {z | ∃ r ∈ R, |z 0 - r 0| + |z 1 - r 1 - t * (z 0 - r 0)| ≤ 2}

/-- The signed distance outside the central strip. -/
def excess (H x : ℝ) := max (x - H) 0 - max (-H - x) 0

theorem excess_cont (H : ℝ) : Continuous (excess H) := by unfold excess; fun_prop

theorem excess_at (H : ℝ) (h : 0 ≤ H) : excess H H = 0 := by
  unfold excess
  rw [max_eq_right (by linarith : H - H ≤ 0), max_eq_right (by linarith : -H-H ≤ 0)]
  ring

theorem excess_tip (H : ℝ) (h : 0 ≤ H) : excess H (H + 2) = 2 := by
  unfold excess
  rw [max_eq_left (by linarith : 0 ≤ H + 2 - H),
    max_eq_right (by linarith : -H - (H+2) ≤ 0)]
  ring

private theorem excess_spec (H x u : ℝ) (hu : -H ≤ u) (hu' : u ≤ H) :
    -H ≤ x - excess H x ∧ x - excess H x ≤ H ∧
      |x - u| = |excess H x| + |(x - excess H x) - u| := by
  unfold excess
  rcases le_total H x with h|h
  · rw [max_eq_left (by linarith : 0 ≤ x-H),
        max_eq_right (by linarith : -H-x ≤ 0), abs_of_nonneg (by linarith : 0 ≤ x-u),
        abs_of_nonneg (by linarith : 0 ≤ x-H-0),
        abs_of_nonneg (by linarith : 0 ≤ x-(x-H-0)-u)]
    exact ⟨by linarith, by linarith, by ring⟩
  rw [max_eq_right (by linarith : x-H ≤ 0)]
  rcases le_total x (-H) with h'|h'
  · rw [max_eq_left (by linarith : 0 ≤ -H-x),
        abs_of_nonpos (by linarith : x-u ≤ 0),
        abs_of_nonpos (by linarith : 0-(-H-x) ≤ 0),
        abs_of_nonpos (by linarith : x-(0-(-H-x))-u ≤ 0)]
    exact ⟨by linarith, by linarith, by ring⟩
  rw [max_eq_right (by linarith : -H-x ≤ 0)]
  simp [h,h']

def endpoint (b : Fin m → Plane) : Plane := ∑ i, b i

theorem endpoint_mem (b : Fin m → Plane) : endpoint b ∈ zonotope b := by
  refine ⟨fun _ => 1, Zono.mem_cube.mpr (by intro i; norm_num), ?_⟩
  simp [endpoint]

/-- All slopes in the remainder are at most L in absolute value, after
orienting each segment toward the right. -/
def Shallow (b : Fin m → Plane) (L : ℝ) : Prop :=
  ∀ i, 0 ≤ b i 0 ∧ |b i 1| ≤ L * b i 0

private theorem endpoint_bound {b : Fin m → Plane} {L : ℝ} (hb : Shallow b L)
    {r : Plane} (hr : r ∈ zonotope b) :
    r 0 ≤ endpoint b 0 ∧ |endpoint b 1 - r 1| ≤ L * (endpoint b 0 - r 0) := by
  obtain ⟨c, hc, rfl⟩ := hr
  simp only [endpoint, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (hb i).1 (Zono.mem_cube.mp hc i).2
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hi : 0 ≤ 1 - c i := sub_nonneg.mpr (Zono.mem_cube.mp hc i).2
  rw [← one_sub_mul, abs_mul, abs_of_nonneg hi, ← one_sub_mul, mul_left_comm L]
  exact mul_le_mul_of_nonneg_left (hb i).2 hi

private theorem move_right {b : Fin m → Plane} {L : ℝ} (hb : Shallow b L)
    {r : Plane} (hr : r ∈ zonotope b) {z : ℝ} (hz : r 0 ≤ z) (hz' : z ≤ endpoint b 0) :
    ∃ r' ∈ zonotope b, r' 0 = z ∧ |r' 1 - r 1| ≤ L * (z - r 0) := by
  rcases hz.eq_or_lt with h|h
  · exact ⟨r, hr, h, by simp [h]⟩
  have hd : 0 < endpoint b 0 - r 0 := by linarith
  let s := (z - r 0) / (endpoint b 0 - r 0)
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hz) hd.le
  have hs' : s ≤ 1 := (div_le_one hd).mpr (by linarith)
  have he : s * (endpoint b 0 - r 0) = z - r 0 := div_mul_cancel₀ _ hd.ne'
  refine ⟨_, Zono.convex b (endpoint_mem b) hr hs (sub_nonneg.mpr hs') (by ring), ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [he]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show s * endpoint b 1 + (1 - s) * r 1 - r 1 = s * (endpoint b 1 - r 1) by ring,
      abs_mul, abs_of_nonneg hs, ← he, mul_left_comm L]
  exact mul_le_mul_of_nonneg_left (endpoint_bound hb hr).2 hs

private theorem move_to {b : Fin m → Plane} {L : ℝ} (hb : Shallow b L)
    {r : Plane} (hr : r ∈ zonotope b) {z : ℝ}
    (hz : -(endpoint b 0) ≤ z) (hz' : z ≤ endpoint b 0) :
    ∃ r' ∈ zonotope b, r' 0 = z ∧ |r' 1 - r 1| ≤ L * |z - r 0| := by
  rcases le_total (r 0) z with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact move_right hb hr h hz'
  have h' : (-r) 0 ≤ -z := neg_le_neg h
  obtain ⟨r', hr', he, hb'⟩ := move_right hb ((Zono.symm b _).mp hr) h' (by linarith)
  refine ⟨-r', (Zono.symm b r').mp hr', by simp [he], ?_⟩
  simp only [Pi.neg_apply] at hb' ⊢
  rw [abs_of_nonpos (sub_nonpos.mpr h),
      show -r' 1 - r 1 = -(r' 1 - -r 1) by ring, abs_neg,
      show -(z - r 0) = -z - -r 0 by ring]
  exact hb'


private theorem vertical_estimate {t L d e Y Y' : ℝ}
    (ht : |t| + L ≤ 1) (h : |Y'| ≤ L * |d-e|) (he : |d| = |e| + |d-e|)
    (hy : |d| + |Y - t*d| ≤ 2) :
    |e| + |Y - Y' - t*e| ≤ 2 := by
  have h₁ := abs_add_le (Y - t*d) (t * (d-e) - Y')
  rw [show Y - t*d + (t*(d-e) - Y') = Y - Y' - t*e by ring] at h₁
  have h₂ := abs_sub (t * (d-e)) Y'
  rw [abs_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_right ht (abs_nonneg (d-e))
  linarith only [h₁,h₂,h₃,h,he,hy]

/-- For every point we may choose a decomposition where the diamond
contributes exactly the excess of its horizontal coordinate over the strip. -/
theorem mem_caps_iff {b : Fin m → Plane} {L t : ℝ} (hb : Shallow b L)
    (ht : |t| + L ≤ 1) (z : Plane) :
    z ∈ caps (zonotope b) t ↔ ∃ r ∈ zonotope b,
      z 0 - r 0 = excess (endpoint b 0) (z 0) ∧
      |z 0 - r 0| + |z 1 - r 1 - t * (z 0 - r 0)| ≤ 2 := by
  refine ⟨?_, fun ⟨r,hr,_,h⟩ => ⟨r, hr, h⟩⟩
  rintro ⟨r,hr,h⟩
  have hu : -(endpoint b 0) ≤ r 0 := by
    have h' := (endpoint_bound hb ((Zono.symm b _).mp hr)).1
    simp only [Pi.neg_apply] at h'
    linarith
  obtain ⟨hz, hz', he⟩ := excess_spec _ (z 0) _ hu (endpoint_bound hb hr).1
  obtain ⟨r',hr',hr'₀,hr'₁⟩ := move_to hb hr hz hz'
  let e := excess (endpoint b 0) (z 0)
  have he' : z 0 - r' 0 = e := by rw [hr'₀]; dsimp [e]; ring
  refine ⟨r',hr',he',?_⟩
  rw [he', show z 1 - r' 1 = z 1 - r 1 - (r' 1 - r 1) by ring]
  have heq : z 0 - e - r 0 = z 0 - r 0 - e := by ring
  rw [heq] at hr'₁ he
  exact vertical_estimate ht hr'₁ he h

theorem caps_eq_shear {b : Fin m → Plane} {L t : ℝ} (hb : Shallow b L)
    (ht : |t| + L ≤ 1) :
    caps (zonotope b) t =
      shear (excess (endpoint b 0)) t '' caps (zonotope b) 0 := by
  let β := excess (endpoint b 0)
  have h₀ : |(0 : ℝ)| + L ≤ 1 := by linarith [abs_nonneg t, abs_zero (α := ℝ)]
  have step (z : Plane) :
      shear β t z ∈ caps (zonotope b) t ↔ z ∈ caps (zonotope b) 0 := by
    rw [mem_caps_iff hb ht, mem_caps_iff hb h₀]
    simp only [shear, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, sub_zero]
    refine exists_congr fun r => and_congr_right fun _ => and_congr_right fun hr => ?_
    have hr' : z 0 - r 0 = β (z 0) := hr
    rw [show t * β (z 0) + z 1 - r 1 - t * (z 0 - r 0) = z 1 - r 1 by rw [hr']; ring]
  ext z
  constructor
  · intro hz
    have he : shear β t (shear β (-t) z) = z := by simpa using shear_cancel β (-t) z
    exact ⟨_, (step _).mp (he.symm ▸ hz), he⟩
  · rintro ⟨x,hx,rfl⟩
    exact (step _).mpr hx

/-- A finite set of strict slope inequalities gives one displacement
that works simultaneously for every generator. -/
theorem shallow_of_strict {b : Fin m → Plane}
    (h : ∀ i, b i = 0 ∨ |b i 1| < b i 0) (hne : ∃ i, b i ≠ 0) :
    0 < endpoint b 0 ∧ ∃ L < 1, Shallow b L := by
  obtain ⟨i, hi⟩ := hne
  have hpos (j : Fin m) (hj : b j ≠ 0) : 0 < b j 0 :=
    (abs_nonneg _).trans_lt ((h j).resolve_left hj)
  constructor
  · unfold endpoint
    rw [Finset.sum_apply]
    apply Finset.sum_pos' _ ⟨i, Finset.mem_univ _, hpos i hi⟩
    intro j _
    by_cases hj : b j = 0
    · simp [hj]
    · exact (hpos j hj).le
  let s := fun j => |b j 1| / b j 0
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ s ⟨i, Finset.mem_univ _⟩
  refine ⟨s k, ?_, ?_⟩
  · by_cases h₀ : b k = 0
    · simp [s,h₀]
    · exact (div_lt_one (hpos k h₀)).mpr ((h k).resolve_left h₀)
  intro j
  by_cases hj : b j = 0
  · simp [hj]
  · exact ⟨(hpos j hj).le, (div_le_iff₀ (hpos j hj)).mp (hk j (Finset.mem_univ _))⟩

theorem span_of_full {a : Fin m → Plane} (h : (interior (zonotope a)).Nonempty) :
    Submodule.span ℝ (range a) = ⊤ := by
  rw [Zono.span_iff, ← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_nonempty_interior'
  rw [Zono.image_cube] at h
  exact h.mono (interior_mono (image_subset_range _ _))

/-- Nonzero remainder gives a genuine middle strip and hence a strict
improvement among zonotopes of the same list length. -/
theorem caps_improve {b : Fin m → Plane}
    (h : ∀ i, b i = 0 ∨ |b i 1| < b i 0) (hne : ∃ i, b i ≠ 0)
    (lists : ∀ t, ∃ d : Fin m → Plane, zonotope d = caps (zonotope b) t)
    (hi : (interior (caps (zonotope b) 0)).Nonempty) :
    ∃ d : Fin m → Plane, Submodule.span ℝ (range d) = ⊤ ∧
      iso (caps (zonotope b) 0) < iso (zonotope d) := by
  obtain ⟨hp, L, hL, hb⟩ := shallow_of_strict h hne
  let R := zonotope b
  let K := caps R 0
  let p := endpoint b
  let q : Plane := ![p 0 + 2, p 1]
  let β := excess (p 0)
  have hβ : Continuous β := excess_cont _
  have hpm : p ∈ K := ⟨p, endpoint_mem b, by norm_num⟩
  have hqm : q ∈ K := ⟨p, endpoint_mem b, by norm_num [q]⟩
  have he : β (q 0) ≠ 0 := by
    change excess (p 0) (p 0 + 2) ≠ 0
    rw [excess_tip _ hp.le]
    norm_num
  obtain ⟨d₀, hd₀⟩ := lists 0
  change zonotope d₀ = K at hd₀
  have hc : IsCompact K := hd₀ ▸ Zono.compact d₀
  have hv : Convex ℝ K := hd₀ ▸ Zono.convex d₀
  let t := 1 - L
  have ht : 0 < t := sub_pos.mpr hL
  have hs := shear_strict hc hv hi hβ hpm hqm hp.ne' (excess_at _ hp.le) he ht
  have ht' : |t| + L ≤ 1 := by rw [abs_of_pos ht]; dsimp [t]; linarith
  obtain ⟨s,hs₁,hs₂⟩ : ∃ s : ℝ, |s| + L ≤ 1 ∧ iso K < iso (shear β s '' K) :=
    hs.elim (fun hh => ⟨t,ht',hh⟩) (fun hh => ⟨-t,by rw [abs_neg]; exact ht',hh⟩)
  obtain ⟨d,hd⟩ := lists s
  rw [caps_eq_shear hb hs₁] at hd
  refine ⟨d, span_of_full ?_, hd.symm ▸ hs₂⟩
  rw [hd]
  let A := shearEquiv hβ s
  change (interior (A '' K)).Nonempty
  rw [← A.image_interior]
  exact hi.image A

end Slide
end Segments
