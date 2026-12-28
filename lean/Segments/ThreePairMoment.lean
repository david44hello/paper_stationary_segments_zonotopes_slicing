-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.ThreePairSupport
public import Segments.ThreePairRadius
public import Segments.ThreePairScalar
public import Segments.ThreePairFull

@[expose] public section
noncomputable section
namespace Segments
namespace ThreePair

set_option autoImplicit false
open Set MeasureTheory

open Chord Chord.Stats Chord.Forward
variable {Q : Set (Vec 2)} {m r : Vec 2 → ℝ} {b c δ : ℝ}

variable {A : ℝ}

/-- Only the vanishing of horizontal-vertical mixed moments is used here. -/
def Orthogonal (Q : Set (Vec 2)) (m r : Vec 2 → ℝ) : Prop :=
  ∀ l : Vec 2 →ₗ[ℝ] ℝ, avg Q (fun x => R Q r x * (m x * l x)) = 0

theorem orthogonal_of_cov (hd : Data Q m r b) (hb : 0 < b)
    (hK : Body (band Q m r)) (hi : cov (band Q m r) = 1) : Orthogonal Q m r := by
  intro l
  have hv (i : Fin 2) : avg Q (fun x => R Q r x * (m x * x i)) = 0 := by
    have h := avg_second hd hb hK 0 i.succ
    simpa [hi, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero i)] using h.symm
  have hf (i : Fin 2) : IntegrableOn (fun x => R Q r x * (m x * x i)) Q :=
    int_data hd (fun x v w => w/avg Q r * (v * x i)) (by fun_prop)
  let a (i : Fin 2) := l (Pi.single i 1)
  have ht (x : Vec 2) : l x = x 0 * a 0 + x 1 * a 1 := by
    have he : x = x 0 • Pi.single (0 : Fin 2) (1:ℝ) + x 1 • Pi.single (1 : Fin 2) (1:ℝ) := by
      ext i
      fin_cases i <;> simp
    exact (congrArg l he).trans (by simp [a, map_add, map_smul])
  have he : (fun x => R Q r x * (m x * l x)) = fun x =>
      a 0 * (R Q r x * (m x * x 0)) + a 1 * (R Q r x * (m x * x 1)) := by
    funext x
    rw [ht]
    ring
  rw [he, avg_add ((hf 0).const_mul _) ((hf 1).const_mul _), avg_mul, avg_mul, hv, hv]
  ring

theorem peak_upper (hd : Data Q m r b) (hb : 0 < b) (x : Vec 2) (hx : x ∈ Q) :
    R Q r x ≤ R Q r 0 := by
  obtain ⟨l, hl⟩ := support hd
  exact div_le_div_of_nonneg_right (sub_nonneg.mp ((abs_nonneg _).trans (hl x hx)))
    (avg_r_pos hb hd).le

theorem peak_one (hd : Data Q m r b) (hb : 0 < b) : 1 ≤ R Q r 0 := by
  have hi : IntegrableOn (R Q r) Q := int_data hd (fun _ _ w => w/avg Q r) (by fun_prop)
  have h := avg_mono hd.body hi (integrableOn_const hd.body.compact.measure_lt_top.ne)
    (peak_upper hd hb)
  rwa [mean hb hd, avg_const hd.body] at h

/-- Integrate (A-Y)(Y+t)² ≥ 0 for centered width Y. Choosing t later
avoids divisions by the peak excess or variance. -/
theorem third_le (hd : Data Q m r b) (hb : 0 < b) (ha : R Q r 0 = 1+A) (t : ℝ) :
    w Q r ≤ (A-2*t)*z Q r + A*t^2 := by
  have hg := cubic hd hb (A*t^2) (2*A*t-t^2) (A-2*t) (-1)
  have hw : 0 ≤ A*t^2 + (A-2*t)*z Q r + -1*w Q r := by
    rw [← hg]
    apply average_nonneg hd.body
    intro x hx
    have hh := peak_upper hd hb x hx
    exact (mul_nonneg (show 0 ≤ A-(R Q r x-1) by linarith) (sq_nonneg (R Q r x-1+t))).trans_eq
      (by ring)
  linarith only [hw]

theorem shear_moment (hd : Data Q m r b) (hb : 0 < b) (ho : Orthogonal Q m r)
    (ha : R Q r 0 = 1+A) (l : Vec 2 →ₗ[ℝ] ℝ)
    (hl : ∀ x ∈ Q, |m x-l x| ≤ r 0-r x) :
    s Q m r + avg Q (fun x => R Q r x * (l x)^2) ≤
      (avg Q r)^2 * (A^2 + (1-2*A)*z Q r + w Q r) := by
  have hp := avg_r_pos hb hd
  have hc := l.continuous_of_finiteDimensional
  have hs : IntegrableOn (fun x => R Q r x * (m x)^2) Q :=
    int_data hd (fun _ v w => w/avg Q r * v^2) (by fun_prop)
  have hi : IntegrableOn (fun x => R Q r x * (l x)^2) Q :=
    int_data hd (fun x _ w => w/avg Q r * l x^2) (by fun_prop)
  have hj : IntegrableOn (fun x => R Q r x * (m x * l x)) Q :=
    int_data hd (fun x v w => w/avg Q r * (v*l x)) (by fun_prop)
  let F := fun y : ℝ => A^2 + (A^2-2*A)*(y-1)+(1-2*A)*(y-1)^2+1*(y-1)^3
  have hk : IntegrableOn (fun x => F (R Q r x)) Q :=
    int_data hd (fun _ _ w => F (w/avg Q r)) (by unfold F; fun_prop)
  have hdif : IntegrableOn (fun x =>
      R Q r x * (m x)^2 + R Q r x * l x^2 - 2*(R Q r x*(m x*l x))) Q :=
    by simpa only [Pi.add_def, Pi.sub_def] using (hs.add hi).sub (hj.const_mul 2)
  have hle := avg_mono hd.body hdif (hk.const_mul ((avg Q r)^2)) (by
    intro x hx
    have he : r 0-r x = avg Q r * (A - (R Q r x-1)) := by
      rw [show A - (R Q r x-1) = R Q r 0 - R Q r x by linarith]
      rw [R, R, mul_sub, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne']
    have hr : 0 ≤ R Q r x := div_nonneg (hb.le.trans (hd.width x hx)) hp.le
    have hsq := sq_le_sq.mpr ((hl x hx).trans (le_abs_self _))
    rw [he] at hsq
    unfold F
    linarith only [mul_le_mul_of_nonneg_left hsq hr])
  have ha' : IntegrableOn (fun x => R Q r x * m x^2 + R Q r x * l x^2) Q := by
    simpa only [Pi.add_def] using hs.add hi
  rw [avg_sub ha' (hj.const_mul _), avg_add hs hi, avg_mul, ho l, avg_mul] at hle
  unfold F at hle
  rw [cubic hd hb] at hle
  unfold s
  linarith only [hle]

end ThreePair
end Segments

