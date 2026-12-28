-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Primary
public import Segments.BoxDefs

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace Primary

open Chord Chord.Stats Real
variable {h : ℕ}

/-- Enclosures for one cap interval. All endpoints represent exact values. -/
structure Band (α : Type*) where
  n : α
  xl : α
  xu : α
  a : α
  δ : α
  B : α
  ε : α
  F₅ : α
  F₃ : α
  V : α

namespace Band
variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] (b : Band α)

def ft : α := b.a / (1+b.a*b.xu^2)
def beta : α := 3-1/b.B
def gain : α := b.a/b.B-3-b.ε
def tighten (l : α) := max l (b.xl*b.ft)
def floorAt (u : α) : α :=
  4*u*b.B^2 + u^2 * (4/5*b.F₅ - 4*b.B^2*b.F₃ - 8*b.B^3*b.ε*b.xu^2)
def lower (m : α) := max 0 (1-b.xu*m)
def upper (l : α) := 1-b.xl*b.tighten l
def floor (l m : α) :=
  min (3/2) (max 0 (min (b.floorAt (b.lower m)) (b.floorAt (b.upper l))))

def box (l m : α) : Box.Data α :=
  let η := Box.Data.eta b.n
  let F := b.floor l m
  ⟨b.n-1, b.xl, b.xu, b.tighten l, m, b.lower m, b.upper l, b.ft, b.beta, b.gain, η,
   F/(Box.Data.K b.n - (1+η)*F), b.V⟩

def impossible (l m : α) : Prop := 1 ≤ b.xl*l ∨ m < b.xl*b.ft

def allowed (l m : α) : Prop :=
  1 ≤ b.beta ∧ 0 < b.gain ∧ (1+Box.Data.eta b.n)*b.floor l m < Box.Data.K b.n

instance (l m : α) : Decidable (b.impossible l m) := by unfold impossible; infer_instance
instance (l m : α) : Decidable (b.allowed l m) := by unfold allowed; infer_instance

end Band

/-- Only moment and width inequalities are needed for the analytic reduction.
They will be supplied by cap and radial comparison at the endpoints. -/
structure Evidence (h : ℕ) (Q : Set (Vec h)) (m r : Vec h → ℝ) (c x y : ℝ)
    (b : Band ℝ) : Prop where
  dim : b.n = (h:ℝ)+1
  xlo : 0 ≤ b.xl
  xl_le : b.xl ≤ x
  le_xu : x ≤ b.xu
  ha : 0 < b.a
  hthird : b.a * z Q r ≤ 3*z Q r + w Q r
  hB : 0 < b.B
  hB2 : b.B^2 ≤ 2*(1-High.D b.n)^2
  heps : 0 ≤ b.ε
  hpair : avg Q (fun t => m t ^ 2) ≤ s Q m r / b.B + b.ε*u Q r*z Q r
  fifth : b.F₅ ≤ Cap.F h c (1-High.D b.n) (High.D b.n) 5
  third : Cap.F h c (1-High.D b.n) (High.D b.n) 3 ≤ b.F₃
  reciprocal : High.K b.n * W Q r / z Q r ≤ b.V

variable {b : Band ℝ} {l m x y u₀ : ℝ}

theorem band_limits (hx : 0 < x) (ha : 0 < b.a)
    (hx₀ : 0 ≤ b.xl) (hxl : b.xl ≤ x) (hxu : x ≤ b.xu)
    (hyl : l ≤ y) (hyu : y ≤ m)
    (hu : 0 < u₀) (hue : u₀ = 1-x*y) (hsub : u₀*(1+b.a*x^2) ≤ 1) :
    ¬ b.impossible l m ∧ (b.box l m).Encloses x y u₀ := by
  have hxu₀ := hx.trans_le hxu
  have hf : b.ft ≤ y/x := by
    refine le_trans ?_ (ratio_lower hx ha hue hsub)
    unfold Band.ft
    gcongr
  have hft : 0 < b.ft := by unfold Band.ft; positivity
  have hl : b.xl*b.ft ≤ y := by
    apply le_trans (mul_le_mul_of_nonneg_right hxl hft.le)
    rw [mul_comm]
    exact (le_div_iff₀ hx).mp hf
  have hlow : 0 ≤ b.tighten l := (mul_nonneg hx₀ hft.le).trans (le_max_right _ _)
  have ht : b.tighten l ≤ y := max_le hyl hl
  have hy := hlow.trans ht
  have hL : b.lower m ≤ u₀ := by
    refine max_le hu.le ?_
    rw [hue]
    gcongr
  have hU : u₀ ≤ b.upper l := by
    rw [hue, Band.upper]
    gcongr
  have hlt : b.xl*l < 1 := by
    have := (mul_le_mul_of_nonneg_left (le_max_left l (b.xl*b.ft)) hx₀).trans
      (show b.xl*b.tighten l ≤ x*y by gcongr)
    linarith only [this,hu,hue]
  exact ⟨not_or.mpr ⟨hlt.not_ge, (hl.trans hyu).not_gt⟩,
    hx₀, hlow, le_max_left _ _, hxl, hxu, ht, hyu, hL, hU, hf⟩

variable {Q : Set (Vec h)} {m₀ r : Vec h → ℝ} {b₀ c : ℝ}

theorem sound_box (hh : 2 ≤ h) (hp : Published.VarianceBound)
    (hd : Data Q m₀ r b₀) (hb : 0 < b₀) (hK : Body (band Q m₀ r))
    (hi : cov (band Q m₀ r) = 1)
    (hell : (cov Q-1).trace = 3*t Q r - avg Q (fun k => m₀ k^2))
    (hx : 0 < x) (hz : z Q r = x^2) (hu : 0 < u Q r) (hue : u Q r = 1-x*y)
    (hs : 0 ≤ s Q m₀ r)
    (H : Cap.Matched Q (residual Q r (High.D ((h:ℝ)+1))) c)
    (E : Evidence h Q m₀ r c x y b)
    (hl : l ≤ y) (hm : y ≤ m) (ha : b.allowed l m) :
    let d := b.box l m
    ¬ b.impossible l m ∧ d.Encloses x y (u Q r) ∧
      Traceless.Inputs (cov Q) x y (u Q r) d.β d.e (d.β*y+u Q r*x*d.e)
        (2*(y-u Q r*x)) d.η d.lam d.V := by
  have hn := E.dim
  have hδ : 0 < High.D b.n := by rw [hn]; unfold High.D; positivity
  have hδ' : High.D b.n < 1 := by
    rw [hn, High.D, div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) h]
  have hthird : s Q m₀ r ≤ 1-u Q r*(1+b.a*z Q r) := by
    linarith only [basic hd hb hK hi,mul_le_mul_of_nonneg_left E.hthird hu.le]
  have hsub : u Q r*(1+b.a*x^2) ≤ 1 := by rw [← hz]; linarith only [hthird,hs]
  obtain ⟨hnp,hen⟩ := band_limits hx E.ha E.xlo E.xl_le E.le_xu hl hm hu hue hsub
  refine ⟨hnp, hen, ?_⟩
  have hF : b.floor l m ≤ loss Q m₀ r := by
    have hs' := E.hB2
    rw [← hn] at H
    exact interval_floor hd hb hK hi H hδ hδ' E.hB E.hB2 E.heps E.hpair
      (show z Q r ≤ b.xu^2 by rw [hz]; exact pow_le_pow_left₀ hx.le E.le_xu _)
      E.fifth E.third hen.ulo_nonneg hen.ulo_le hen.le_uhi (min_le_right _ _)
  have hF₀ : 0 ≤ b.floor l m := le_min (by norm_num) (le_max_left _ _)
  obtain ⟨hβ,he,hden⟩ := ha
  have hden' : (1+High.η ((h:ℝ)+1))*b.floor l m < High.K ((h:ℝ)+1) := by
    rw [← hn]; exact hden
  have hV := E.reciprocal
  rw [hn] at hV
  have hyy := hen.ylo_nonneg.trans hen.ylo_le
  have hh' := scaled_inputs hh hp hd hb hK hi hell hx hz hyy hu hue
    E.hB hβ he E.hpair hthird hF₀ hF hden' hV
  dsimp only [Band.box]
  rw [hn]
  exact hh'

end Primary
end Segments
