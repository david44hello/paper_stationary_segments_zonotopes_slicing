-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.ThreeTestEnds

@[expose] public section
noncomputable section
namespace Segments
namespace ThreeTest

set_option autoImplicit false

-- Affine and quadratic extrema on intervals.
open Three

theorem min_mul_ends {l x r : ℝ} (a : ℝ) (hl : l ≤ x) (hr : x ≤ r) :
    min (a*l) (a*r) ≤ a*x := by
  rcases le_total 0 a with h | h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl h)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hr h)

/-- A supporting line at x bounds at least one of the two endpoint values
by the value at x. We only need this for concave quadratics. -/
private theorem min_of_support {l x r : ℝ} (hl : l ≤ x) (hr : x ≤ r) (f : ℝ → ℝ)
    (a : ℝ) (h : ∀ y, f y ≤ f x + a*(y-x)) : min (f l) (f r) ≤ f x := by
  rcases le_total 0 a with ha | ha
  · exact (min_le_left _ _).trans ((h l).trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hl))))
  · exact (min_le_right _ _).trans ((h r).trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr hr))))

variable {d : Bounds} {c t z u W α F3 F5 : ℝ} {C : Mat 2}

private theorem corners_le (A : Estimates c t z u W α C F3 F5)
    (H : Encloses d c t z u W F3 F5) (s e : ℚ) (E : ℝ)
    (hs : 0 < (s : ℝ)) (he : E ≤ (e : ℝ)) :
    (corners d s e : ℝ) ≤ shift t u F3 s E := by
  have hu : u*(1+z) = 1-t := (eq_div_iff (by linarith only [A.hz] : 1+z ≠ 0)).mp A.u_eq
  dsimp only [corners]
  push_cast
  refine (add_le_add (min_mul_ends _ H.tl H.tr) (min_mul_ends _ H.ul H.ur)).trans ?_
  calc
    _ ≤ (2-1/(s : ℝ))*t + ((F3-(1+z)-E)/(s : ℝ))*u := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (sub_le_sub H.excess he) hs.le) A.hu.le)
    _ = _ := by
      unfold shift
      simp only [div_eq_mul_inv]
      linear_combination -(s : ℝ)⁻¹ * hu

theorem shift_bounds (A : Estimates c t z u W α C F3 F5)
    (H : Encloses d c t z u W F3 F5) :
    0 ≤ (B0 d : ℝ) ∧ (B0 d : ℝ) ≤ maxShift c t z u F3 d.δ := by
  rw [B0, Rat.cast_max, Rat.cast_zero, Rat.cast_max, maxShift]
  refine ⟨le_max_left _ _, max_le (le_trans ?_ (le_max_left _ _))
    (max_le_max ?_ ?_)⟩
  · refine le_trans ?_ A.half
    have ht : 0 ≤ 1-t := by linarith only [A.t_lt]
    have := A.hz
    unfold halfShift
    positivity
  · have hh := corners_le A H (1/2) (3/20*d.z) (3/20*z) (by norm_num)
      (by push_cast; exact mul_le_mul_of_nonneg_left H.zu (by norm_num))
    push_cast at hh
    exact hh
  · have hp : 0 < (d.δ : ℝ) := H.delta.1
    have hf := corners_le A H (1/3+2/3*d.δ) (6*d.m*(2/3)^3*d.δ^4*(66/25))
      (cost c d.δ) (by push_cast; positivity) (by
        unfold cost
        push_cast
        gcongr
        exact H.mass)
    push_cast at hf
    exact hf

private theorem cast_rev (Z B γ x : ℚ) :
    (rev Z B γ x : ℝ) = reverseBound x Z ((1-(x : ℝ))/(1+(Z : ℝ))) B γ := by
  dsimp only [rev, reverseBound]
  push_cast
  rfl

private theorem rev_min {l r B γ Z : ℝ} (hl : l ≤ t) (hr : t ≤ r)
    (hZ : 0 < 1+Z) (hg : γ ≤ 1/2) :
    min (reverseBound l Z ((1-l)/(1+Z)) B γ) (reverseBound r Z ((1-r)/(1+Z)) B γ) ≤
      reverseBound t Z ((1-t)/(1+Z)) B γ := by
  apply min_of_support hl hr (fun x => reverseBound x Z ((1-x)/(1+Z)) B γ)
    ((2*(1-γ)*(1-2*t-B)+(4*γ-2))/(1+Z))
  intro y
  have hγ : 0 ≤ 1-γ := by linarith
  have hp : 0 ≤ 2*(1-γ)*(1+Z)⁻¹*(y-t)^2 := by positivity
  simp only [reverseBound, div_eq_mul_inv]
  linarith only [hp]

private theorem rev_mono {B γ Z : ℝ} (A : Estimates c t z u W α C F3 F5)
    (hB : 0 ≤ B) (hz : z ≤ Z) (hg : γ ≤ 1/2) :
    reverseBound t Z ((1-t)/(1+Z)) B γ ≤ reverseBound t z u B γ := by
  have ht : 0 ≤ 1-t := by linarith only [A.t_lt]
  have hu : (1-t)/(1+Z) ≤ u := by
    rw [A.u_eq]
    exact div_le_div_of_nonneg_left ht (by linarith only [A.hz]) (by linarith only [hz])
  have hcoef : 0 ≤ 2*(1-γ)*(t+B)+(2-4*γ) := by
    have ht' : 0 ≤ t := by linarith only [A.t_gt]
    have hγ : 0 ≤ 1-γ := by linarith only [hg]
    exact add_nonneg (by positivity) (by linarith only [hg])
  unfold reverseBound
  simp only [div_eq_mul_inv] at hu ⊢
  linarith only [mul_le_mul_of_nonneg_left hu hcoef, hz]

theorem reverse_bounds (A : Estimates c t z u W α C F3 F5)
    (H : Encloses d c t z u W F3 F5) {B : ℚ} (hB : 0 ≤ (B : ℝ))
    (hl : (B : ℝ) ≤ (C-1).trace-t) :
    (R0 d B : ℝ) ≤ Fstar C - 2*z ∧ Fstar C - 2*z ≤ 0 := by
  have hg : (gamma d B : ℝ) ≤ 1/2 := by
    have h : gamma d B ≤ 1/2 := min_le_left _ _
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h
  have hZ : 0 < 1+(d.z : ℝ) := by linarith only [A.hz,H.zu]
  obtain ⟨hrev,h0⟩ := A.reverse_excess B (gamma d B) hB hl hg
  refine ⟨?_,h0⟩
  dsimp only [R0]
  rw [Rat.cast_min, cast_rev, cast_rev]
  exact (rev_min H.tl H.tr hZ hg).trans ((rev_mono A hB H.zu hg).trans hrev)


private theorem quad_min {l x r : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ x) (hr : x ≤ r)
    (a b : ℝ) (hb : 0 ≤ b) : min (a*l^2+b*l) (a*r^2+b*r) ≤ a*x^2+b*x := by
  rcases le_total 0 a with ha | ha
  · refine (min_le_left _ _).trans ?_
    gcongr
  · apply min_of_support hl hr (fun y => a*y^2+b*y) (2*a*x+b)
    intro y
    linarith only [mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg (y-x))]

private theorem alpha_min {l r T B G K : ℝ}
    (hl0 : 0 ≤ l) (hl : l ≤ u) (hr : u ≤ r) (hT : T ≤ 1/2) (hB : 0 ≤ B) :
    min (alphaBound T l G K B) (alphaBound T r G K B) ≤ alphaBound T u G K B := by
  have he (x : ℝ) : alphaBound T x G K B =
      (4/5*K-12*Three.omega^2*G)*x^2 +
      (4*Three.omega^2*(3-2*Three.omega*(2*T-B)))*x := by
    unfold alphaBound
    ring
  rw [he, he, he]
  apply quad_min hl0 hl hr
  unfold Three.omega
  linarith only [hT,hB]

private theorem alpha_mono (A : Estimates c t z u W α C F3 F5)
    (H : Encloses d c t z u W F3 F5) (B : ℝ) :
    alphaBound d.r u d.F3R d.F5L B ≤ alphaBound t u F3 F5 B := by
  have hp : 0 ≤ 4*u*Three.omega^2 := by have := A.hu; positivity
  unfold alphaBound
  refine add_le_add (mul_le_mul_of_nonneg_left H.f5l (by positivity))
    (mul_le_mul_of_nonneg_left ?_ hp)
  unfold Three.omega
  linarith only [mul_le_mul_of_nonneg_left H.f3r A.hu.le, H.tr]

private theorem cast_alphaAt (d : Bounds) (B x : ℚ) :
    (alphaAt d B x : ℝ) = alphaBound d.r x d.F3R d.F5L B := by
  dsimp only [alphaAt, alphaBound, Three.omega]
  push_cast
  rfl

/-- Clipping the lower estimate at zero uses α ≥ 0 independently of
the sign of the expression in (threealpha). -/
theorem clip_bounds (A : Estimates c t z u W α C F3 F5)
    (H : Encloses d c t z u W F3 F5) {B : ℚ} (hB : 0 ≤ (B : ℝ))
    (hs : (B : ℝ) ≤ maxShift c t z u F3 d.δ) (hr : d.r ≤ 1/2) :
    0 ≤ (clip d B : ℝ) ∧ (clip d B : ℝ) ≤ 9/10 ∧ (clip d B : ℝ) ≤ α := by
  have hT := (Rat.cast_le (K := ℝ)).mpr hr
  push_cast at hT
  rw [clip, Rat.cast_min, Rat.cast_max, Rat.cast_min, cast_alphaAt, cast_alphaAt,
    Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
  refine ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _,
    (min_le_right _ _).trans (max_le A.alpha_nonneg ?_)⟩
  exact (alpha_min H.ul0 H.ul H.ur hT hB).trans
    ((alpha_mono A H B).trans (A.alpha d.δ B H.delta hs))

theorem T_bound (A : Estimates c t z u W α C F3 F5)
    (H : Encloses d c t z u W F3 F5) {F : ℚ}
    (hF : (F : ℝ) ≤ 9/10) (ha : (F : ℝ) ≤ α) :
    4*d.l^2 ≤ (219/70-F)*d.W := by
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  have h0 := H.tl0
  have ht := H.tl
  refine le_trans ?_ ((A.threeT F ha).trans
    (mul_le_mul_of_nonneg_left H.wu (by linarith only [hF])))
  gcongr

private theorem N_bound (H : Encloses d c t z u W F3 F5) {B F : ℚ}
    (hf : 0 ≤ (F : ℝ)) (hF : (F : ℝ) ≤ 9/10) :
    1+t+(N0 d B F : ℝ) ≤ forwardBound t B W F := by
  have hlam := (lam_bounds hf hF).1
  have hr : 0 ≤ rStar := by norm_num [rStar,eta]
  have ht : 0 ≤ (d.l : ℝ) := H.tl0
  have hsq : max (rStar*(d.l : ℝ)-B) 0 ^ 2 ≤ (rStar*t-B)^2 := by
    rw [← sq_abs (rStar*t-B)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le
      ((sub_le_sub_right (mul_le_mul_of_nonneg_left H.tl hr) _).trans (le_abs_self _))
      (abs_nonneg _)) _
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht H.tl 2) hr
  have h₂ := mul_le_mul_of_nonneg_left hsq (show 0 ≤ lam F/2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left H.wu (show 0 ≤ K by norm_num [K])
  dsimp only [N0]
  push_cast
  change 1+t+((B : ℝ)+(B : ℝ)^2+rStar*(d.l : ℝ)^2+lam F/2*
    (max (rStar*(d.l : ℝ)-B) 0)^2-K*d.W/2) ≤ _
  unfold forwardBound
  linarith only [h₁,h₂,h₃]

theorem P_bound (A : Estimates c t z u W α C F3 F5)
    (H : Encloses d c t z u W F3 F5) {B F : ℚ}
    (hB : 0 ≤ (B : ℝ)) (hl : (B : ℝ) ≤ (C-1).trace-t)
    (hf : 0 ≤ (F : ℝ)) (hF : (F : ℝ) ≤ 9/10) (ha : (F : ℝ) ≤ α) :
    min ((1-d.l)*N0 d B F) ((1-d.r)*N0 d B F) ≤ d.r^2+d.z := by
  have hp : 0 < 1+z := by linarith only [A.hz]
  have hu : u*(1+z) = 1-t := (eq_div_iff hp.ne').mp A.u_eq
  have hdet : (1-t)*C.det ≤ 1+z := by
    rw [← hu, mul_right_comm]
    exact mul_le_of_le_one_left hp.le A.det_le
  have ht : 0 ≤ 1-t := by linarith only [A.t_lt]
  have hN := (N_bound H (B := B) hf hF).trans (A.threeP B F hB hl hf hF ha)
  have ht2 := pow_le_pow_left₀ (show 0 ≤ t by linarith only [A.t_gt]) H.tr 2
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_min]
  push_cast
  rw [min_comm, mul_comm (1-(d.r : ℝ)), mul_comm (1-(d.l : ℝ))]
  refine (min_mul_ends _ (sub_le_sub_left H.tr 1) (sub_le_sub_left H.tl 1)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hN ht, hdet, ht2, H.zu]

end ThreeTest
end Segments
