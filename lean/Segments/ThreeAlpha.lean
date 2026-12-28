-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Floor
public import Segments.ThreeModel
public import Segments.ThreeDet

@[expose] public section
noncomputable section
namespace Segments
namespace Three

set_option autoImplicit false
open Set MeasureTheory Chord Chord.Stats

open Chord.Forward

def omega : ℝ := 9/25

/-- The shift after replacing s by its matched model upper bound. -/
def shift (t u F3 a E : ℝ) := 2*t-(1-u*F3+u*E)/a

def alphaBound (t u F3 F5 B : ℝ) :=
  4/5*u^2*F5+4*u*omega^2*(3*(1-u*F3)-2*omega*(2*t-B))

def admissible (c δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ min (1/3) (1/(5*Cap.P 2 c))

def threshold (δ : ℝ) := 1/3 + 2/3*δ
def cost (c δ : ℝ) := 6*Cap.m 2 c*(2/3)^3*δ^4*(66/25)

def maxShift (c t z u F3 δ : ℝ) :=
  max (shift t u F3 (1/2) (3/20*z)) (shift t u F3 (threshold δ) (cost c δ))

/-- Precisely the two midpoint inputs from Section 7, on the same cap. -/
structure Midpoints (Q : Set (Vec 2)) (m r : Vec 2 → ℝ) (c : ℝ) : Prop where
  half : avg Q (fun x => m x^2) ≤ (s Q m r+u Q r*(3/20*z Q r))/(1/2)
  full : ∀ δ, admissible c δ →
    avg Q (fun x => m x^2) ≤ (s Q m r+u Q r*cost c δ)/threshold δ

variable {Q : Set (Vec 2)} {m r : Vec 2 → ℝ} {b c a E B δ : ℝ}

theorem u_pos (hd : Chord.Data Q m r b) (hb : 0 < b) : 0 < u Q r :=
  div_pos (pow_pos (avg_r_pos hb hd) _) (by norm_num)

theorem s_nonneg (hd : Chord.Data Q m r b) (hb : 0 < b) : 0 ≤ s Q m r := by
  apply average_nonneg hd.body
  exact fun x hx => mul_nonneg (div_pos (hb.trans_le (hd.width x hx)) (avg_r_pos hb hd)).le
    (sq_nonneg _)

theorem model_s (hd : Chord.Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hi : cov (band Q m r) = 1) (H : Cap.Matched Q (residual Q r (2/3)) c) :
    s Q m r ≤ 1-u Q r*Cap.F 2 c (1/3) (2/3) 3 := by
  have hc := matched_cube hd hb H (by norm_num) (by norm_num)
  rw [show (1:ℝ)-2/3 = 1/3 by norm_num] at hc
  linarith only [basic hd hb hK hi, mul_le_mul_of_nonneg_left hc (u_pos hd hb).le]

theorem model_E (H : Cap.Matched Q (residual Q r (2/3)) c) :
    3/2*z Q r*(1+z Q r) ≤ Cap.F 2 c (1/3) (2/3) 3 - (1+z Q r) := by
  have hz := matched_width H (by norm_num)
  have h2 := model_second H.param'
  rw [← hz] at h2
  have he := model_estimate H.param' hz
  rw [h2] at he
  exact he

theorem model_t (hd : Chord.Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hi : cov (band Q m r) = 1) (H : Cap.Matched Q (residual Q r (2/3)) c) :
    3/2*(1-t Q r)*z Q r ≤ t Q r := by
  rw [t_eq hd hb]
  linarith only [s_nonneg hd hb, model_s hd hb hK hi H,
    mul_le_mul_of_nonneg_left (model_E H) (u_pos hd hb).le]

theorem shift_eq (hd : Chord.Data Q m r b) (hb : 0 < b)
    (H : Cap.Matched Q (residual Q r (2/3)) c) (a E : ℝ) :
    shift (t Q r) (u Q r) (Cap.F 2 c (1/3) (2/3) 3) a E =
      (2-1/a)*t Q r + u Q r*(Cap.F 2 c (1/3) (2/3) 3 - Cap.F 2 c (1/3) (2/3) 2 - E)/a := by
  rw [model_second H.param', ← matched_width H (by norm_num), t_eq hd hb, shift]
  ring

theorem threeshift (hd : Chord.Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hi : cov (band Q m r) = 1) (H : Cap.Matched Q (residual Q r (2/3)) c)
    (hell : (cov Q - 1).trace = 3*t Q r - avg Q (fun x => m x^2)) (ha : 0 < a)
    (hm : avg Q (fun x => m x^2) ≤ (s Q m r+u Q r*E)/a) :
    shift (t Q r) (u Q r) (Cap.F 2 c (1/3) (2/3) 3) a E ≤ (cov Q-1).trace-t Q r := by
  have h := hm.trans (div_le_div_of_nonneg_right
    (add_le_add_left (model_s hd hb hK hi H) (u Q r*E)) ha.le)
  unfold shift
  linarith only [h,hell]

theorem half_shift (hd : Chord.Data Q m r b) (hb : 0 < b)
    (H : Cap.Matched Q (residual Q r (2/3)) c) :
    halfShift (t Q r) (z Q r) ≤
      shift (t Q r) (u Q r) (Cap.F 2 c (1/3) (2/3) 3) (1/2) (3/20*z Q r) := by
  unfold halfShift shift
  rw [t_eq hd hb]
  have hu := (u_pos hd hb).le
  linarith only [mul_le_mul_of_nonneg_left (model_E H) hu,
    mul_nonneg hu (sq_nonneg (z Q r))]

/-- Use the tangent at omega in the midpoint term. The separate coefficient L
allows the cubic part of the cap comparison to absorb the midpoint cost. -/
private theorem loss_tangent (hd : Chord.Data Q m r b) (hb : 0 < b)
    (H : Cap.Matched Q (residual Q r (2/3)) c) {L : ℝ} (hL : L^2 ≤ 2*(1/3 : ℝ)^2) :
    (u Q r)^2 * (4/5*Cap.F 2 c (1/3) (2/3) 5-4*L^2*Cap.F 2 c (1/3) (2/3) 3) +
      4*(u Q r)^2*L^2*(1+3*z Q r+w Q r) + 12*u Q r*omega^2*s Q m r -
      8*u Q r*omega^3*avg Q (fun x => m x^2) ≤ loss Q m r := by
  let U := u Q r
  have hu : 0 < U := u_pos hd hb
  let f (x : Vec 2) := fifthCost L (R Q r x)
  let g (x : Vec 2) := R Q r x ^ 3
  let j (x : Vec 2) := R Q r x * m x ^ 2
  let k (x : Vec 2) := m x ^ 2
  have i₁ : IntegrableOn (fun x => U^2*f x) Q :=
    int_data hd (fun _ _ y => U^2*fifthCost L (y/avg Q r)) (by unfold fifthCost; fun_prop)
  have i₂ : IntegrableOn (fun x => 4*U^2*L^2*g x) Q :=
    int_data hd (fun _ _ y => 4*U^2*L^2*(y/avg Q r)^3) (by fun_prop)
  have i₃ : IntegrableOn (fun x => 12*U*omega^2*j x) Q :=
    int_data hd (fun _ v y => 12*U*omega^2*(y/avg Q r*v^2)) (by fun_prop)
  have i₄ : IntegrableOn (fun x => 8*U*omega^3*k x) Q :=
    int_data hd (fun _ v _ => 8*U*omega^3*v^2) (by fun_prop)
  have i₁₂ : IntegrableOn (fun x => U^2*f x+4*U^2*L^2*g x) Q := i₁.add i₂
  have i₁₂₃ : IntegrableOn (fun x => U^2*f x+4*U^2*L^2*g x+12*U*omega^2*j x) Q :=
    i₁₂.add i₃
  have ht : avg Q (fun x => U^2*f x+4*U^2*L^2*g x+12*U*omega^2*j x-8*U*omega^3*k x) ≤
      loss Q m r := by
    refine avg_mono hd.body (i₁₂₃.sub i₄)
      (int_data hd (fun _ v y => y/avg Q r * (4*y^4/45 + 4*v^2*y^2/3)) (by fun_prop)) ?_
    intro x hx
    have hR : 0 < R Q r x := div_pos (hb.trans_le (hd.width x hx)) (avg_r_pos hb hd)
    have hmul : r x = R Q r x * avg Q r := (div_mul_cancel₀ _ (avg_r_pos hb hd).ne').symm
    change U^2*f x+4*U^2*L^2*g x+12*U*omega^2*j x-8*U*omega^3*k x ≤
      R Q r x * (4*r x^4/45 + 4*m x^2*r x^2/3)
    rw [hmul]
    have homega : 0 < omega := by norm_num [omega]
    have h₀ := mul_nonneg (mul_nonneg (sq_nonneg (R Q r x-omega))
      (show 0 ≤ R Q r x+2*omega by positivity)) (mul_nonneg hu.le (sq_nonneg (m x)))
    dsimp only [f,g,j,k,U,u,fifthCost] at h₀ ⊢
    linarith only [h₀]
  rw [avg_sub i₁₂₃ i₄, avg_add i₁₂ i₃, avg_add i₁ i₂, avg_mul, avg_mul, avg_mul, avg_mul] at ht
  have hg : avg Q g = 1+3*z Q r+w Q r := by
    have he : g = (fun x => 1+3*(R Q r x-1)+3*(R Q r x-1)^2+1*(R Q r x-1)^3) := by
      funext x; dsimp [g]; ring
    rw [he, cubic hd hb, one_mul]
  rw [hg] at ht
  have hcap := fifth_cap H (by norm_num) (by norm_num)
    (B := L) (by norm_num at hL ⊢; exact hL)
  rw [show (1:ℝ)-2/3 = 1/3 by norm_num] at hcap
  change U^2 * avg Q (fun x => fifthCost L (R Q r x)) + 4*U^2*L^2*(1+3*z Q r+w Q r) +
    12*U*omega^2*s Q m r - 8*U*omega^3*avg Q (fun x => m x^2) ≤ loss Q m r at ht
  dsimp only [U] at ht
  linarith only [ht, mul_le_mul_of_nonneg_left hcap (sq_nonneg (u Q r))]

private theorem coefficient (ha : 1/3 ≤ a) (ha' : a ≤ 5/9) :
    0 ≤ omega^2*(3-2*omega/a) ∧ omega^2*(3-2*omega/a) ≤ 2*(1/3:ℝ)^2 := by
  have hp : 0 < a := by linarith
  have hlo : 162/125 ≤ 2*omega/a := (le_div_iff₀ hp).mpr (by unfold omega; linarith)
  have hhi : 2*omega/a ≤ 54/25 := (div_le_iff₀ hp).mpr (by unfold omega; linarith)
  unfold omega at *
  constructor <;> linarith

theorem threealpha_of_shift (hd : Chord.Data Q m r b) (hb : 0 < b)
    (hK : Body (band Q m r)) (hi : cov (band Q m r) = 1)
    (H : Cap.Matched Q (residual Q r (2/3)) c)
    (ha : 1/3 ≤ a) (ha' : a ≤ 5/9) (hm : avg Q (fun x => m x^2) ≤ (s Q m r+u Q r*E)/a)
    (hB : B ≤ shift (t Q r) (u Q r) (Cap.F 2 c (1/3) (2/3) 3) a E) :
    alphaBound (t Q r) (u Q r) (Cap.F 2 c (1/3) (2/3) 3) (Cap.F 2 c (1/3) (2/3) 5) B ≤
      loss Q m r := by
  let L := Real.sqrt (omega^2*(3-2*omega/a))
  obtain ⟨hn,hu⟩ := coefficient ha ha'
  have hL : L^2 = omega^2*(3-2*omega/a) := Real.sq_sqrt hn
  have ht := loss_tangent hd hb H (L := L) (hL.le.trans hu)
  have hmul : 0 ≤ 8*u Q r*omega^3 := by
    have := u_pos hd hb
    unfold omega
    positivity
  have he := congrArg (fun y => 4*u Q r*L^2*y) (basic hd hb hK hi)
  have h₁ := mul_le_mul_of_nonneg_left hm hmul
  have h₂ := mul_le_mul_of_nonneg_left hB hmul
  unfold shift at h₂
  unfold alphaBound
  simp only [hL, div_eq_mul_inv _ a] at ht he h₁ h₂ ⊢
  linarith only [ht, he, h₁, h₂]

theorem threshold_bounds (hδ : admissible c δ) : 1/3 ≤ threshold δ ∧ threshold δ ≤ 5/9 := by
  unfold threshold
  constructor <;> linarith [hδ.1, (le_min_iff.mp hδ.2).1]

theorem threealpha (hd : Chord.Data Q m r b) (hb : 0 < b)
    (hK : Body (band Q m r)) (hi : cov (band Q m r) = 1)
    (H : Cap.Matched Q (residual Q r (2/3)) c) (hm : Midpoints Q m r c)
    (hδ : admissible c δ)
    (hB : B ≤ maxShift c (t Q r) (z Q r) (u Q r) (Cap.F 2 c (1/3) (2/3) 3) δ) :
    alphaBound (t Q r) (u Q r) (Cap.F 2 c (1/3) (2/3) 3) (Cap.F 2 c (1/3) (2/3) 5) B ≤
      loss Q m r := by
  rcases le_max_iff.mp hB with hh | hf
  · exact threealpha_of_shift hd hb hK hi H (by norm_num : (1:ℝ)/3 ≤ 1/2)
      (by norm_num) hm.half hh
  · exact threealpha_of_shift hd hb hK hi H (threshold_bounds hδ).1 (threshold_bounds hδ).2
      (hm.full δ hδ) hf

theorem max_shift_le (hd : Chord.Data Q m r b) (hb : 0 < b)
    (hK : Body (band Q m r)) (hi : cov (band Q m r) = 1)
    (H : Cap.Matched Q (residual Q r (2/3)) c) (hm : Midpoints Q m r c)
    (hell : (cov Q - 1).trace = 3*t Q r - avg Q (fun x => m x^2)) (hδ : admissible c δ) :
    maxShift c (t Q r) (z Q r) (u Q r) (Cap.F 2 c (1/3) (2/3) 3) δ ≤
      (cov Q-1).trace-t Q r := by
  exact max_le (threeshift hd hb hK hi H hell (by norm_num : (0:ℝ) < 1/2) hm.half)
    (threeshift hd hb hK hi H hell
      (lt_of_lt_of_le (by norm_num) (threshold_bounds hδ).1) (hm.full δ hδ))

end Three
end Segments
