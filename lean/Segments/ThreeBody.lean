-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.ThreeAlpha
public import Segments.PlanarTheorems

@[expose] public section
noncomputable section
namespace Segments
namespace Three

set_option autoImplicit false
open Set MeasureTheory Chord Chord.Stats

/-- The hypotheses of ProductAt 2, with the value D = 2/3 specialized. -/
structure Normalized (Q : Set (Vec 2)) (m r : Vec 2 → ℝ) (b : ℝ) : Prop where
  hb : 0 < b
  hd : Chord.Data Q m r b
  body : Body (band Q m r)
  iso : cov (band Q m r) = 1
  lower : ∀ x ∈ Q, 1-2/3 ≤ R Q r x
  ell : (cov Q-1).trace = 3*t Q r - avg Q (fun x => m x^2)
  hz : 0 < z Q r

variable {Q : Set (Vec 2)} {m r : Vec 2 → ℝ} {b c B F γ : ℝ}

private theorem k_eq : High.K ((↑(2:ℕ):ℝ)+1) = K := by
  norm_num [High.K, High.q, K]

private theorem eta_eq : High.η ((↑(2:ℕ):ℝ)+1) = eta := by
  norm_num [High.η, High.K, High.μ, High.q, eta]

private theorem trace_coeff :
    let n : ℝ := (↑(2:ℕ):ℝ)+1
    n*(High.K n-n*High.μ n) = 219/70 := by
  norm_num [High.K, High.μ, High.q]

namespace Normalized

variable (A : Normalized Q m r b)
include A

theorem matched : ∃ c, Cap.Matched Q (residual Q r (2/3)) c :=
  match_cap le_rfl A.hd A.hb A.hz A.lower (by norm_num)

theorem W_le : W Q r ≤ 3*z Q r := by
  have h := reciprocal A.hd A.hb A.lower (by norm_num)
  rw [div_eq_mul_inv, show ((1:ℝ)-2/3)⁻¹ = 3 by norm_num, mul_comm (z Q r)] at h
  exact h

omit A in
theorem W_cap (H : Cap.Matched Q (residual Q r (2/3)) c) :
    W Q r ≤ Cap.F 2 c (1/3) (2/3) (-1) - 1 := by
  have h := matched_reciprocal H (by norm_num) (by norm_num)
  rw [show (1:ℝ)-2/3 = 1/3 by norm_num] at h
  exact h

theorem threeT (hp : Published.VarianceBound) (hF : F ≤ loss Q m r) :
    4*(t Q r)^2 ≤ (219/70-F)*W Q r := by
  have h := Forward.trace_bound le_rfl A.hb A.hd A.body A.iso hp A.ell
  dsimp only at h
  have he := trace_coeff
  dsimp only at he
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hF _) (Forward.W_nonneg A.hb A.hd))

theorem t_sq (hp : Published.VarianceBound) :
    (t Q r)^2 ≤ 47/20*z Q r := by
  have h := A.threeT hp (loss_nonneg A.hd A.hb)
  linarith only [h,A.W_le,A.hz]

theorem t_lt (hp : Published.VarianceBound) (H : Cap.Matched Q (residual Q r (2/3)) c) :
    t Q r < 1/2 := by
  have hw := (W_cap H).trans_lt (reciprocal_model H.param')
  have h := A.threeT hp (loss_nonneg A.hd A.hb)
  nlinarith only [hw,h,sq_nonneg (t Q r-1/2)]

theorem t_pos (H : Cap.Matched Q (residual Q r (2/3)) c) : 0 < t Q r := by
  have hu := u_pos A.hd A.hb
  have hz := A.hz
  have hut : 0 < 1-t Q r := by rw [t_eq A.hd A.hb, sub_sub_cancel]; positivity
  exact lt_of_lt_of_le (by positivity) (model_t A.hd A.hb A.body A.iso H)

theorem threeP (hp : Published.VarianceBound) (H : Cap.Matched Q (residual Q r (2/3)) c)
    (hB : 0 ≤ B) (hl : B ≤ (cov Q-1).trace-t Q r)
    (hf : 0 ≤ F) (hF : F ≤ 9/10) (ha : F ≤ loss Q m r) :
    forwardBound (t Q r) B (W Q r) F ≤ (cov Q).det := by
  have hden := lam_den hF
  rw [← k_eq, ← eta_eq] at hden
  have ht := Forward.conditional_trace le_rfl A.hb A.hd A.body A.iso hp A.ell ha hden.ne'
  dsimp only at ht
  rw [k_eq,eta_eq] at ht
  exact forward_det A.hd.body.cov_posDef (A.t_lt hp H) hf hF hB
    (by linarith only [hl]) ht

/-- Theorem 1.3 on the whitened plane, specialized by the shared reverse test. -/
theorem planar :
    let J := 1-(cov Q)⁻¹
    (J*J).trace + 3/4*J.trace^2 ≤ 2*z Q r :=
  Reverse.planar_trace_bound A.hd.body theorem_1_3 (measurable_R A.hd) (R_bound A.hd)
    (mean A.hb A.hd) (horizontal A.hd A.hb A.body A.iso)

theorem threereverse (H : Cap.Matched Q (residual Q r (2/3)) c)
    (hdet : u Q r*(cov Q).det ≤ 1)
    (hB : 0 ≤ B) (hl : B ≤ (cov Q-1).trace-t Q r) (hg : γ ≤ 1/2) :
    let J := 1-(cov Q)⁻¹
    let excess := (J*J).trace + 3/4*J.trace^2 - 2*z Q r
    reverseBound (t Q r) (z Q r) (u Q r) B γ ≤ excess ∧ excess ≤ 0 :=
  ⟨reverse_det A.hd.body.cov_posDef hdet (A.t_pos H).le hB (by linarith only [hl]) hg,
    sub_nonpos.mpr A.planar⟩

theorem t_gt (hp : Published.VarianceBound) (H : Cap.Matched Q (residual Q r (2/3)) c)
    (hdet : u Q r*(cov Q).det ≤ 1)
    (hm : avg Q (fun x => m x^2) ≤ (s Q m r+u Q r*(3/20*z Q r))/(1/2)) :
    3/40 < t Q r := by
  by_contra! ht
  have hz := A.hz
  have hB : 0 ≤ halfShift (t Q r) (z Q r) := by
    have ht' : 0 < 1-t Q r := by linarith
    unfold halfShift
    positivity
  have hl := (half_shift A.hd A.hb H).trans
    (threeshift A.hd A.hb A.body A.iso H A.ell (by norm_num : (0:ℝ) < 1/2) hm)
  have hg : 7*t Q r/4 ≤ 1/2 := by linarith
  have hr := A.threereverse H hdet hB hl hg
  exact (large_t hz (model_t A.hd A.hb A.body A.iso H) (A.t_sq hp) (t_eq A.hd A.hb)
    (hr.1.trans hr.2)).not_ge ht

end Normalized

end Three
end Segments
