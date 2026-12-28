-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.ThreeBody

@[expose] public section
noncomputable section
namespace Segments
namespace Three

set_option autoImplicit false
open Set MeasureTheory Chord Chord.Stats

/-- The planar variance expression before any additional loss. -/
def Fstar (C : Mat 2) :=
  let J := 1-C⁻¹
  (J*J).trace + 3/4*J.trace^2

/-- Scalar and matrix data available on the contradiction branch. Here C is
the covariance of the two-dimensional base and α is the actual loss. -/
structure Estimates (c t z u W α : ℝ) (C : Mat 2) (F3 F5 : ℝ) : Prop where
  param : c ∈ Ioc 0 1
  width : z = (2/3)^2 * Cap.v 2 c
  hz : 0 < z
  hu : 0 < u
  u_eq : u = (1-t)/(1+z)
  posDef : C.PosDef
  det_le : u*C.det ≤ 1
  s0 : 0 ≤ 1-u*F3
  excess : 3/2*z*(1+z) ≤ F3-(1+z)
  t_lower : 3/2*(1-t)*z ≤ t
  t_sq : t^2 ≤ 47/20*z
  t_gt : 3/40 < t
  t_lt : t < 1/2
  W_nonneg : 0 ≤ W
  W_le : W ≤ 3*z
  W_cap : W ≤ Cap.F 2 c (1/3) (2/3) (-1)-1
  W_lt : W < 3/10
  alpha_nonneg : 0 ≤ α
  half : halfShift t z ≤ shift t u F3 (1/2) (3/20*z)
  shift_le : ∀ δ, admissible c δ → maxShift c t z u F3 δ ≤ (C-1).trace-t
  alpha : ∀ δ B, admissible c δ → B ≤ maxShift c t z u F3 δ → alphaBound t u F3 F5 B ≤ α
  threeT : ∀ F, F ≤ α → 4*t^2 ≤ (219/70-F)*W
  threeP : ∀ B F, 0 ≤ B → B ≤ (C-1).trace-t → 0 ≤ F → F ≤ 9/10 → F ≤ α →
    forwardBound t B W F ≤ C.det
  reverse_excess : ∀ B γ, 0 ≤ B → B ≤ (C-1).trace-t → γ ≤ 1/2 →
    reverseBound t z u B γ ≤ Fstar C - 2*z ∧ Fstar C - 2*z ≤ 0

/-- Specialization to the same geometric data and the same matched cap throughout. -/
abbrev BodyEstimates (Q : Set (Vec 2)) (m r : Vec 2 → ℝ) (c : ℝ) :=
  Estimates c (t Q r) (z Q r) (u Q r) (W Q r) (loss Q m r) (cov Q)
    (Cap.F 2 c (1/3) (2/3) 3) (Cap.F 2 c (1/3) (2/3) 5)

theorem Normalized.estimates {Q : Set (Vec 2)} {m r : Vec 2 → ℝ} {b c : ℝ}
    (A : Normalized Q m r b) (hp : Published.VarianceBound)
    (H : Cap.Matched Q (residual Q r (2/3)) c) (hm : Midpoints Q m r c)
    (hdet : u Q r*(cov Q).det ≤ 1) :
    BodyEstimates Q m r c where
  param := H.param
  width := matched_width H (by norm_num)
  hz := A.hz
  hu := u_pos A.hd A.hb
  u_eq := (eq_div_iff (by linarith [A.hz] : 1+z Q r ≠ 0)).mpr (by rw [t_eq A.hd A.hb]; ring)
  posDef := A.hd.body.cov_posDef
  det_le := hdet
  s0 := (s_nonneg A.hd A.hb).trans (model_s A.hd A.hb A.body A.iso H)
  excess := model_E H
  t_lower := model_t A.hd A.hb A.body A.iso H
  t_sq := A.t_sq hp
  t_gt := A.t_gt hp H hdet hm.half
  t_lt := A.t_lt hp H
  W_nonneg := Forward.W_nonneg A.hb A.hd
  W_le := A.W_le
  W_cap := Normalized.W_cap H
  W_lt := (Normalized.W_cap H).trans_lt (reciprocal_model H.param')
  alpha_nonneg := loss_nonneg A.hd A.hb
  half := half_shift A.hd A.hb H
  shift_le := fun _ hδ => max_shift_le A.hd A.hb A.body A.iso H hm A.ell hδ
  alpha := fun _ _ hδ hB => threealpha A.hd A.hb A.body A.iso H hm hδ hB
  threeT := fun _ => A.threeT hp
  threeP := fun _ _ => A.threeP hp H
  reverse_excess := fun _ _ => A.threereverse H hdet

theorem Estimates.threereverse {c t z u W α F3 F5 : ℝ} {C : Mat 2}
    (A : Estimates c t z u W α C F3 F5) (B γ : ℝ) (hB : 0 ≤ B)
    (hl : B ≤ (C-1).trace-t) (hg : γ ≤ 1/2) : reverseBound t z u B γ ≤ 0 := by
  have h := A.reverse_excess B γ hB hl hg
  exact h.1.trans h.2

/-- All three necessary inequalities at a single choice of parameters. The
caller can use any upper bound V for W and any certified lower bound F. -/
theorem Estimates.tests {c t z u W α F3 F5 δ B F V γ : ℝ} {C : Mat 2}
    (A : Estimates c t z u W α C F3 F5) (hδ : admissible c δ)
    (hB : 0 ≤ B) (hs : B ≤ maxShift c t z u F3 δ)
    (hf : 0 ≤ F) (hF : F ≤ 9/10) (ha : F ≤ alphaBound t u F3 F5 B)
    (hW : W ≤ V) (hg : γ ≤ 1/2) :
    4*t^2 ≤ (219/70-F)*V ∧ u*forwardBound t B V F ≤ 1 ∧ reverseBound t z u B γ ≤ 0 := by
  have hl := hs.trans (A.shift_le δ hδ)
  have hα := ha.trans (A.alpha δ B hδ hs)
  refine ⟨(A.threeT F hα).trans (mul_le_mul_of_nonneg_left hW (by linarith only [hF])), ?_,
    A.threereverse B γ hB hl hg⟩
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ (A.threeP B F hB hl hf hF hα))
    A.hu.le) A.det_le
  unfold forwardBound K
  linarith only [hW]

/-- Inputs from the midpoint estimates, for a matched cap on the normalized body. -/
def MidpointInput : Prop :=
  ∀ {Q : Set (Vec 2)} {m r : Vec 2 → ℝ} {b c : ℝ}, Normalized Q m r b →
    Cap.Matched Q (residual Q r (2/3)) c → Midpoints Q m r c

/-- The extra planar variance information may depend on all original chord data
and on the matched parameter. It is independent of the forward loss α. -/
abbrev LossData :=
  Set (Vec 2) → (Vec 2 → ℝ) → (Vec 2 → ℝ) → ℝ → ℝ → Prop

/-- The separate planar loss proof may use the preceding determinant estimates. -/
def LossInput (L : LossData) : Prop :=
  ∀ {Q : Set (Vec 2)} {m r : Vec 2 → ℝ} {b c : ℝ}, Normalized Q m r b →
    Cap.Matched Q (residual Q r (2/3)) c → Midpoints Q m r c →
    BodyEstimates Q m r c → L Q m r b c

/-- Keep the body, matching proof and loss information available together.
In particular the reverse comparison can still be sharpened on this very Q. -/
def Verifier (L : LossData) : Prop :=
  ∀ {Q : Set (Vec 2)} {m r : Vec 2 → ℝ} {b c : ℝ}, Normalized Q m r b →
    Cap.Matched Q (residual Q r (2/3)) c → Midpoints Q m r c →
    BodyEstimates Q m r c → L Q m r b c → False

theorem product_of_verifier (hp : Published.VarianceBound) (hm : MidpointInput)
    {L : LossData} (hloss : LossInput L) (hv : Verifier L) : ProductAt 2 := by
  intro Q m r b hb hd hK hi hl hell hz
  have hδ : High.D ((↑(2:ℕ):ℝ)+1) = 2/3 := by norm_num [High.D]
  rw [hδ] at hl
  have A : Normalized Q m r b := ⟨hb,hd,hK,hi,hl,hell,hz⟩
  obtain ⟨c,H⟩ := A.matched
  by_contra! hdet
  have mid := hm A H
  have est := A.estimates hp H mid hdet
  exact hv A H mid est (hloss A H mid est)

end Three
end Segments
