-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Necessary
public import Segments.Tail
public import Segments.PairScale
public import Segments.PairGrid

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace Chord.Stats
open Forward

variable {h : ℕ} {Q : Set (Vec h)} {m r : Vec h → ℝ} {b B δ ε c : ℝ}

/-- The derivative of the fifth-minus-cubic cost is convex on the admissible
range, by the tangent inequality applied to fourth powers. -/
theorem fifth_deriv_convex {d : ℝ} (hd : 0 ≤ d) (hb : B^2 ≤ 2*d^2) :
    ConvexOn ℝ (Ici d) (fun x : ℝ => 4*x^4 - 12*B^2*x^2) := by
  have ht {x y : ℝ} (hx : d ≤ x) (hy : d ≤ y) :
      4*x^4 - 12*B^2*x^2 + (16*x^3 - 24*B^2*x)*(y-x) ≤ 4*y^4 - 12*B^2*y^2 := by
    have hbr : 0 ≤ y^2 + 2*x*y + 3*x^2 - 3*B^2 := by
      nlinarith [mul_le_mul hx hy hd (hd.trans hx)]
    linarith only [mul_nonneg (sq_nonneg (y-x)) hbr]
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a e ha he hsum
  let t := a*x+e*y
  have hmid : d ≤ t := (convex_Ici d) hx hy ha he hsum
  have h₁ := mul_le_mul_of_nonneg_left (ht hmid hx) ha
  have h₂ := mul_le_mul_of_nonneg_left (ht hmid hy) he
  simp only [smul_eq_mul]
  change 4*t^4-12*B^2*t^2 ≤ _
  have heq : a*(x-t)+e*(y-t) = 0 := by
    rw [show a*(x-t)+e*(y-t) = t-(a+e)*t by dsimp [t]; ring, hsum]
    ring
  linear_combination h₁ + h₂ - (4*t^4-12*B^2*t^2)*hsum - (16*t^3-24*B^2*t)*heq

def fifthCost (B x : ℝ) := 4/5 * x^5 - 4*B^2*x^3

theorem fifth_cap (H : Cap.Matched Q (residual Q r δ) c)
    (hp : 0 < δ) (hlt : δ < 1) (hb : B^2 ≤ 2*(1-δ)^2) :
    4/5 * Cap.F h c (1-δ) δ 5 - 4*B^2 * Cap.F h c (1-δ) δ 3 ≤
      avg Q (fun x => fifthCost B (R Q r x)) := by
  have hder (x : ℝ) (_ : x ∈ Ici (1-δ)) :
      HasDerivAt (fifthCost B) (4*x^4-12*B^2*x^2) x := by
    unfold fifthCost
    convert ((((hasDerivAt_id' x).pow 5).const_mul (4/5)).sub
      (((hasDerivAt_id' x).pow 3).const_mul (4*B^2))) using 1
    norm_num
    ring
  have he := H.convex_deriv hp.le hder (fifth_deriv_convex (sub_nonneg.mpr hlt.le) hb)
  simp_rw [recover hp] at he
  refine le_trans (le_of_eq ?_) he
  have ec (a : ℝ) (k : ℕ) :
      Cap.expect h c (fun x => a * ((1-δ)+δ*x)^k) =
        a * Cap.expect h c (fun x => ((1-δ)+δ*x)^k) := by
    unfold Cap.expect
    simp_rw [mul_assoc a]
    rw [intervalIntegral.integral_const_mul, mul_add, mul_left_comm ((1-c)^h) a]
  rw [show (fun x => fifthCost B (1-δ+δ*x)) = (fun x => 4/5 * (1-δ+δ*x)^5 - 4*B^2 * (1-δ+δ*x)^3)
    from rfl, Cap.expect_sub _ _ (by fun_prop) (by fun_prop), ec, ec]
  simp only [Cap.F, show (3:ℤ) = ((3:ℕ):ℤ) by rfl,
    show (5:ℤ) = ((5:ℕ):ℤ) by rfl, zpow_natCast]

theorem loss_floor (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hi : cov (band Q m r) = 1)
    (H : Cap.Matched Q (residual Q r δ) c) (hp : 0 < δ) (hlt : δ < 1)
    (hB : 0 < B) (hB2 : B^2 ≤ 2*(1-δ)^2)
    (hpair : avg Q (fun x => m x^2) ≤ s Q m r/B + ε*u Q r*z Q r) :
    4*u Q r*B^2 + (u Q r)^2 * (4/5*Cap.F h c (1-δ) δ 5 -
      4*B^2*Cap.F h c (1-δ) δ 3 - 8*B^3*ε*z Q r) ≤ loss Q m r := by
  let U := u Q r
  have hu : 0 < U := div_pos (pow_pos (avg_r_pos hb hd) _) (by norm_num)
  let f (x : Vec h) := fifthCost B (R Q r x)
  let g (x : Vec h) := R Q r x ^ 3
  let j (x : Vec h) := R Q r x * m x ^ 2
  let k (x : Vec h) := m x ^ 2
  have i₁ : IntegrableOn (fun x => U^2 * f x) Q :=
    int_data hd (fun _ _ y => U^2*fifthCost B (y/avg Q r)) (by unfold fifthCost; fun_prop)
  have i₂ : IntegrableOn (fun x => 4*U^2*B^2 * g x) Q :=
    int_data hd (fun _ _ y => 4*U^2*B^2 * (y/avg Q r)^3) (by fun_prop)
  have i₃ : IntegrableOn (fun x => 12*U*B^2 * j x) Q :=
    int_data hd (fun _ v y => 12*U*B^2 * (y/avg Q r * v^2)) (by fun_prop)
  have i₄ : IntegrableOn (fun x => 8*U*B^3 * k x) Q :=
    int_data hd (fun _ v _ => 8*U*B^3 * v^2) (by fun_prop)
  have i₁₂ : IntegrableOn (fun x => U^2*f x+4*U^2*B^2*g x) Q := i₁.add i₂
  have i₁₂₃ : IntegrableOn (fun x => U^2*f x+4*U^2*B^2*g x+12*U*B^2*j x) Q :=
    i₁₂.add i₃
  have ht : avg Q (fun x => U^2*f x+4*U^2*B^2*g x+12*U*B^2*j x-8*U*B^3*k x) ≤
      loss Q m r := by
    refine avg_mono hd.body (i₁₂₃.sub i₄)
      (int_data hd (fun _ v y => y/avg Q r * (4*y^4/45 + 4*v^2*y^2/3)) (by fun_prop)) ?_
    intro x hx
    have hR : 0 < R Q r x := div_pos (hb.trans_le (hd.width x hx)) (avg_r_pos hb hd)
    have hmul : r x = R Q r x * avg Q r := (div_mul_cancel₀ _ (avg_r_pos hb hd).ne').symm
    change U^2*f x+4*U^2*B^2*g x+12*U*B^2*j x-8*U*B^3*k x ≤
      R Q r x * (4*r x^4/45 + 4*m x^2*r x^2/3)
    rw [hmul]
    have h₀ := mul_nonneg (mul_nonneg (sq_nonneg (R Q r x-B))
      (show 0 ≤ R Q r x+2*B by positivity)) (mul_nonneg hu.le (sq_nonneg (m x)))
    dsimp only [f,g,j,k,U,u,fifthCost] at h₀ ⊢
    linarith only [h₀]
  rw [avg_sub i₁₂₃ i₄, avg_add i₁₂ i₃, avg_add i₁ i₂, avg_mul, avg_mul, avg_mul, avg_mul] at ht
  have hg : avg Q g = 1 + 3*z Q r + w Q r := by
    have he : g = (fun x => 1 + 3*(R Q r x-1) + 3*(R Q r x-1)^2 + 1*(R Q r x-1)^3) := by
      funext x; dsimp [g]; ring
    rw [he, cubic hd hb, one_mul]
  have h₁ := mul_le_mul_of_nonneg_left (fifth_cap H hp hlt hB2) (sq_nonneg U)
  have h₂ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hB).mp
    (show avg Q k - ε*U*z Q r ≤ s Q m r/B by linarith only [hpair]))
    (show 0 ≤ 8*U*B^2 by positivity)
  rw [hg] at ht
  change U^2 * avg Q (fun x => fifthCost B (R Q r x)) + 4*U^2*B^2*(1+3*z Q r+w Q r) +
    12*U*B^2*s Q m r - 8*U*B^3*avg Q k ≤ loss Q m r at ht
  have hc := congrArg (fun y => 4*U*B^2*y) (basic hd hb hK hi)
  dsimp only [U] at h₁ h₂ ht hc
  linarith only [h₁,h₂,ht,hc]

end Chord.Stats
end Segments
