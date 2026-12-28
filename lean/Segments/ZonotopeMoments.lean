-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs
public import Segments.ZonotopeShift

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
namespace Segments

namespace Zono

/-- A bounded solution of the midpoint equation on an interval is affine.
The residual after subtracting the secant doubles on doubling modulo L. -/
private theorem affine_of_midpoint {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hb : ∃ M, ∀ t ∈ Icc 0 L, |f t| ≤ M)
    (he : ∀ b c, 0 ≤ c → c ≤ b → b ≤ L → f b + f c = 2 * f ((b+c)/2)) :
    ∃ u v : ℝ, ∀ t ∈ Icc 0 L, f t = u + v * t := by
  let p := fun t => f 0 + (f L - f 0) / L * t
  let g := fun t => f t - p t
  have h0 : g 0 = 0 := by simp [g, p]
  have hl : g L = 0 := by simp [g, p, div_mul_cancel₀ _ hL.ne']
  have hg (b c : ℝ) (hc : 0 ≤ c) (hcb : c ≤ b) (hbl : b ≤ L) :
      g b + g c = 2 * g ((b+c)/2) := by
    dsimp only [g, p]
    linarith [he b c hc hcb hbl]
  let S := (fun t => |g t|) '' Icc 0 L
  have hs : BddAbove S := by
    obtain ⟨M, hM⟩ := hb
    obtain ⟨N, hN⟩ := (isCompact_Icc (a := 0) (b := L)).exists_bound_of_continuousOn
      (show Continuous p by unfold p; fun_prop).continuousOn
    refine ⟨M + N, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (abs_sub _ _).trans (add_le_add (hM x hx) (by simpa using hN x hx))
  have hbound : sSup S ≤ sSup S / 2 := by
    refine csSup_le ⟨_, 0, ⟨le_rfl,hL.le⟩, rfl⟩ ?_
    rintro _ ⟨x, ⟨hx,hx'⟩, rfl⟩
    obtain ⟨y, hy, hy'⟩ : ∃ y ∈ Icc 0 L, g y = 2 * g x := by
      rcases le_total (2*x) L with h | h
      · refine ⟨2*x, ⟨by linarith,h⟩, ?_⟩
        have H := hg (2*x) 0 le_rfl (by linarith) h
        rwa [h0, add_zero, show (2*x+0)/2 = x by ring] at H
      · refine ⟨2*x-L, ⟨by linarith,by linarith⟩, ?_⟩
        have H := hg L (2*x-L) (by linarith) (by linarith) le_rfl
        rwa [hl, zero_add, show (L+(2*x-L))/2 = x by ring] at H
    have hyb : |g y| ≤ sSup S := le_csSup hs ⟨y,hy,rfl⟩
    rw [hy', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hyb
    change |g x| ≤ _
    linarith
  refine ⟨f 0, (f L - f 0) / L, fun t ht => ?_⟩
  have ht' : |g t| ≤ sSup S := le_csSup hs ⟨t,ht,rfl⟩
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg (g t))))

variable {n : ℕ} {V : Set (Vec n)} {e : Vec n}

private theorem bounded_moments (hk : IsCompact V) (e : Vec n) {f : Vec n → ℝ}
    (hf : Continuous f) (L : ℝ) :
    ∃ M, ∀ t ∈ Icc 0 L, |∫ x in addSegment V e t, f x| ≤ M := by
  refine ⟨∫ x in addSegment V e L, ‖f x‖, fun t ht => ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_set
    (hf.norm.continuousOn.integrableOn_compact (compact_segment hk e L))
    (Eventually.of_forall fun x => norm_nonneg _) ?_)
  apply Eventually.of_forall
  rintro _ ⟨v,hv,s,⟨hs,hs'⟩,rfl⟩
  exact ⟨v,hv,s,⟨by linarith [ht.2], by linarith [ht.2]⟩,rfl⟩

theorem volume_affine (hk : IsCompact V) (hv : Convex ℝ V) (e : Vec n)
    {L : ℝ} (hL : 0 < L) :
    ∃ u v : ℝ, ∀ t ∈ Icc 0 L, volume.real (addSegment V e t) = u + v*t := by
  apply affine_of_midpoint hL
  · simpa using bounded_moments hk e (show Continuous (fun _ : Vec n => (1 : ℝ)) from
      continuous_const) L
  · intro b c hc hbc _
    simpa [mul_comm, one_add_one_eq_two] using shift_identity hk hv e hc hbc
      (show Continuous (fun _ : Vec n => (1 : ℝ)) from continuous_const)

private theorem raw_identity (hk : IsCompact V) (hv : Convex ℝ V) (e : Vec n) (i j : Fin n)
    {b c : ℝ} (hc : 0 ≤ c) (hbc : c ≤ b) :
    (∫ x in addSegment V e b, x i * x j) + (∫ x in addSegment V e c, x i * x j) =
    2 * (∫ x in addSegment V e ((b+c)/2), x i * x j) +
      2 * ((b-c)/2)^2 * e i * e j * volume.real (addSegment V e ((b+c)/2)) := by
  let a := (b+c)/2
  let t := (b-c)/2
  let f := fun x : Vec n => x i * x j
  have hf : Continuous f := by unfold f; fun_prop
  have hg (x : Vec n) :
      f (x + t • e) + f (x + (-t) • e) = 2 * f x + 2 * t^2 * e i * e j := by
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hi : IntegrableOn (fun x => 2 * f x) (addSegment V e a) volume :=
    (continuous_const.mul hf).continuousOn.integrableOn_compact (compact_segment hk _ _)
  have hj : IntegrableOn (fun _ => 2 * t^2 * e i * e j) (addSegment V e a) volume :=
    continuous_const.continuousOn.integrableOn_compact (compact_segment hk _ _)
  rw [shift_identity hk hv e hc hbc hf]
  rw [show (∫ x in addSegment V e a, f (x + t • e) + f (x + (-t) • e)) =
    (∫ x in addSegment V e a, 2 * f x + 2 * t^2 * e i * e j) from
    integral_congr_ae (Eventually.of_forall hg)]
  rw [integral_add hi hj, integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm
    (volume.real (addSegment V e a))]

/-- The raw second moment along a growing segment is a cubic. -/
theorem moment_cubic (hk : IsCompact V) (hv : Convex ℝ V) (e : Vec n) (i j : Fin n)
    {L : ℝ} (hL : 0 < L) :
    ∃ A B C D : ℝ, ∀ t ∈ Icc 0 L, (∫ x in addSegment V e t, x i * x j) =
        A + B * t + C * t^2 + D * t^3 := by
  obtain ⟨u,v,he⟩ := volume_affine hk hv e hL
  let f := fun t => ∫ x in addSegment V e t, x i * x j
  let p := fun t : ℝ => (e i * e j * u) * t^2 + (e i * e j * v/3) * t^3
  have hb : ∃ M, ∀ t ∈ Icc 0 L, |f t - p t| ≤ M := by
    obtain ⟨M,hM⟩ := bounded_moments hk e
      (show Continuous (fun x : Vec n => x i * x j) by fun_prop) L
    obtain ⟨N,hN⟩ := (isCompact_Icc (a := 0) (b := L)).exists_bound_of_continuousOn
      (show Continuous p by unfold p; fun_prop).continuousOn
    exact ⟨M+N, fun x hx => (abs_sub _ _).trans
      (add_le_add (hM x hx) (by simpa using hN x hx))⟩
  have hm (b c : ℝ) (hc : 0 ≤ c) (hbc : c ≤ b) (hbl : b ≤ L) :
      (f b - p b) + (f c - p c) = 2 * (f ((b+c)/2) - p ((b+c)/2)) := by
    have H := raw_identity hk hv e i j hc hbc
    rw [he _ ⟨by linarith,by linarith⟩] at H
    unfold f p
    linear_combination H
  obtain ⟨A,B,h⟩ := affine_of_midpoint (f := fun t => f t - p t) hL hb hm
  refine ⟨A,B,e i * e j * u,e i * e j * v/3,fun t ht => ?_⟩
  rw [add_assoc (A + B*t)]
  exact sub_eq_iff_eq_add.mp (h t ht)

end Zono

end Segments
