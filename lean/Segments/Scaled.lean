-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Floor
public import Segments.Eigen
public import Segments.InverseModel

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace Chord.Stats

open Real
variable {h : ℕ} {Q : Set (Vec h)} {m r : Vec h → ℝ} {b B δ ε c a x y : ℝ}

/-- Elementary bounds before a cap parameter is chosen. -/
theorem scaled_pos (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hi : cov (band Q m r) = 1) (hz : 0 < z Q r) (hp : 0 < δ) (hlt : δ < 1)
    (hl : ∀ p ∈ Q, 1-δ ≤ R Q r p) :
    0 < u Q r ∧ u Q r ≤ 1 ∧ 0 ≤ s Q m r ∧ s Q m r ≤ t Q r := by
  have h₁ := Forward.avg_r_pos hb hd
  have hu : 0 < u Q r := by unfold u; positivity
  have hs : 0 ≤ s Q m r := by
    apply average_nonneg hd.body
    exact fun p h => mul_nonneg ((sub_nonneg.mpr hlt.le).trans (hl p h)) (sq_nonneg _)
  have hc := third_lower hd hb hl hp
  have hw : 0 ≤ 2*z Q r + w Q r := by
    linarith only [hc, mul_le_mul_of_nonneg_right hlt.le hz.le, hz,
      show 0 ≤ z Q r ^ 2/δ by positivity]
  have ht : s Q m r ≤ t Q r := by
    linarith only [basic hd hb hK hi,t_eq hd hb,mul_nonneg hu.le hw]
  exact ⟨hu,by linarith only [ht,hs,t_eq hd hb,mul_pos hu hz],hs,ht⟩

theorem elementary_scale (hsub : u Q r ≤ 1)
    (hz : 0 < z Q r) :
    ∃ x y : ℝ, 0 < x ∧ 0 ≤ y ∧ z Q r = x^2 ∧ u Q r = 1-x*y := by
  refine ⟨√(z Q r), (1-u Q r)/√(z Q r), by positivity,
    div_nonneg (sub_nonneg.mpr hsub) (by positivity), (sq_sqrt hz.le).symm, ?_⟩
  rw [mul_div_cancel₀ _ (sqrt_pos.mpr hz).ne']
  ring

theorem scale_bound {n x y u t W : ℝ} (hn : 3 ≤ n) (hn' : n ≤ 59)
    (hx : 0 < x) (hx' : x ≤ High.D n) (hu' : u ≤ 1)
    (hue : u = 1-x*y) (ht : t = 1-u*(1+x^2))
    (hw : 0 ≤ W) (hw' : W ≤ x^2/(1-High.D n))
    (htrace : 4*t^2 ≤ n*(High.K n-n*High.μ n)*W) :
    0 ≤ y ∧ y ≤ 12 ∧ 2*(y-u*x) = 2*t/x := by
  have hn₀ : 0 < n := by linarith
  have hd : 0 < 1-High.D n := by
    unfold High.D
    field_simp
    linarith
  have htr : 4*t^2 ≤ (n+6)*(3/2)*x^2 := by
    calc
      _ ≤ n*(High.K n-n*High.μ n)*W := htrace
      _ ≤ n*(3/2)*W := by gcongr; exact (High.K_sub_bounds hn₀.le).2
      _ ≤ n*(3/2)*(x^2/(1-High.D n)) := by gcongr
      _ = _ := by unfold High.D at *; field_simp; ring_nf; exact mul_inv_cancel₀ hn₀.ne'
  have htx : 2*t ≤ 10*x := by
    nlinarith only [htr,mul_le_mul_of_nonneg_right hn' (sq_nonneg x),hx,sq_nonneg x]
  have hte : 2*(y-u*x) = 2*t/x := by
    rw [eq_div_iff hx.ne']
    linarith only [hue,ht]
  have hx1 : x ≤ 1 := by linarith
  refine ⟨?_,?_,hte⟩
  · exact nonneg_of_mul_nonneg_right (show 0 ≤ x*y by linarith) hx
  · have hdv := (div_le_iff₀ hx).mpr htx
    linarith only [hte,hdv,mul_le_mul_of_nonneg_right hu' hx.le,hx1]

theorem ratio_lower {u x y a : ℝ} (hx : 0 < x) (ha : 0 < a)
    (hu : u = 1-x*y) (hle : u*(1+a*x^2) ≤ 1) :
    a / (1+a*x^2) ≤ y/x := by
  rw [div_le_div_iff₀ (by positivity) hx]
  apply le_of_mul_le_mul_left _ hx
  rw [hu] at hle
  linarith only [hle]

theorem L_lower {M l s u x y a B ε : ℝ} (hx : 0 < x) (hb : 0 < B)
    (hu : u = 1-x*y) (hM : M ≤ s/B + ε*u*x^2)
    (hs : s ≤ 1-u*(1+a*x^2)) (hl : l = 3*(1-u*(1+x^2)) - M) :
    (3-1/B)*y + u*x*(a/B-3-ε) ≤ l/x := by
  have hM' := hM.trans (add_le_add_left (div_le_div_of_nonneg_right hs hb.le) _)
  rw [le_div_iff₀ hx]
  field_simp at hM' ⊢
  linarith only [hM',congrArg (fun t => B*t) hl,hu,congrArg (fun t => B*t) hu]

theorem scaled_inputs (hh : 2 ≤ h) (hp : Published.VarianceBound)
    (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r)) (hi : cov (band Q m r) = 1)
    (hell : (cov Q-1).trace = 3*t Q r - avg Q (fun x => m x^2))
    (hx : 0 < x) (hz : z Q r = x^2) (hy : 0 ≤ y) (hu : 0 < u Q r)
    (hue : u Q r = 1-x*y) (hB : 0 < B) (hβ : 1 ≤ 3-1/B) (he : 0 < a/B-3-ε)
    (hM : avg Q (fun x => m x^2) ≤ s Q m r/B + ε*u Q r*z Q r)
    (hs : s Q m r ≤ 1-u Q r*(1+a*z Q r))
    {F V : ℝ} (hF : 0 ≤ F) (hFa : F ≤ loss Q m r)
    (hden : (1+High.η ((h:ℝ)+1))*F < High.K ((h:ℝ)+1))
    (hV : High.K ((h:ℝ)+1)*W Q r/z Q r ≤ V) :
    let n := (h:ℝ)+1
    let β := 3-1/B
    let e := a/B-3-ε
    Traceless.Inputs (cov Q) x y (u Q r) β e (β*y+u Q r*x*e)
      (2*(y-u Q r*x)) (High.η n) (F/(High.K n - (1+High.η n)*F)) V := by
  have ht := t_eq hd hb
  rw [hz] at hM hs ht
  have hL := L_lower hx hB hue hM hs (hell.trans (by rw [ht]))
  have hT : 2*(y-u Q r*x) = 2*t Q r/x := by
    rw [eq_div_iff hx.ne']
    linarith only [ht,hue]
  exact Traceless.Inputs.of_cond (by omega : 0 < h) hx hz hy hu hue hT hβ he rfl hL
    hF hden rfl (Forward.conditional_trace hh hb hd hK hi hp hell hFa (sub_pos.mpr hden).ne')
    hV (reverse hh hp hd hb hK hi)

end Chord.Stats
end Segments
