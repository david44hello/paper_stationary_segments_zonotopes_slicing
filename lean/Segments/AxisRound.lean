-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.AxisRoots
public import Segments.AxisIntegral
public import Segments.AxisTail

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false
namespace Axis

/-! Rounded comparisons at the lower support endpoint. -/

def roundedNu (v q : ℝ) := 1/(1-capFactor (hi v q))
def roundedTail (v a q : ℝ) :=
  max 0 ((capTail v (hi v a)-capTail v (lo v q))/(q-a))

variable {v p a q k : ℝ}

theorem roundedNu_bounds (hv : 0 < v) (hq : 0 < q) :
    roundedNu v q ∈ Icc 1 (nu v q) := by
  rw [roundedNu,← nu_formula hv (hi_mem v q)]
  have hp := mul_pos hv (pow_pos (hi_pos v q) 2)
  refine ⟨one_le_nu hv hp,?_⟩
  apply div_le_div_of_nonneg_left _ (trunc_pos hv hq)
  · exact moment_mono (cone_int 3) (fun _ hw => pow_nonneg (sub_nonneg.mpr hw.2) _)
      (by unfold sq; fun_prop) (by unfold sq; fun_prop) (fun w hw => by
        apply le_min (min_le_left _ _)
        apply le_trans _ (le_hi hv hq.le)
        apply le_min (min_le_right _ _)
        exact (min_le_left _ _).trans (by
          simpa [sq] using sq_mono hv.le hw (show (1:ℝ) ∈ unitI by norm_num [unitI]) hw.2))
  rw [cone_three_second hv]
  positivity

theorem cone_call_mono (v : ℝ) (h : ∀ w ∈ unitI, call a (sq v w) ≤ call q (sq v w)) :
    moment (cone 4) (fun w => call a (sq v w)) / (∫ w in unitI, cone 4 w) ≤
    moment (cone 4) (fun w => call q (sq v w)) / (∫ w in unitI, cone 4 w) :=
  div_le_div_of_nonneg_right (moment_mono (cone_int 4)
    (fun _ hw => pow_nonneg (sub_nonneg.mpr hw.2) _)
    (by unfold call sq; fun_prop) (by unfold call sq; fun_prop) h) (cone_pos 4).le

theorem roundedTail_le (hv : 0 < v) (ha : 0 < a) (hq : a < q) :
    roundedTail v a q ≤ tail v a q := by
  refine max_le (tail_bounds v hq).1 ?_
  rw [tail_formula, ← call_four hv (hi_mem v a), ← call_four hv (lo_mem v q)]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hq.le)
  apply sub_le_sub
  · apply cone_call_mono
    intro w hw
    unfold call
    rcases le_total a v with h|h
    · have h' := le_hi hv ha.le
      rw [min_eq_left h] at h'
      exact max_le_max (sub_le_sub_left h' _) le_rfl
    have h' : sq v w ≤ v := by
      simpa [sq] using sq_mono hv.le hw (show (1:ℝ) ∈ unitI by norm_num [unitI]) hw.2
    rw [hi_eq_one hv h,one_pow,mul_one,max_eq_right (sub_nonpos.mpr h')]
    exact le_max_right _ _
  exact cone_call_mono v fun _ _ => max_le_max
    (sub_le_sub_left (lo_le hv (ha.trans hq).le) _) le_rfl

/-! On the upper bracket the table uses exact integrals at rounded cuts. -/

def small₁ (k r : ℝ) :=
  r*(endpoint k*r^2)/mass k*(2/3-k*r/2+2*k^2*r^2/15)

def small₂ (k r : ℝ) :=
  r*(endpoint k*r^2)^2/mass k*(8/15-k*r/3+8*k^2*r^2/105)

def upper₁ (k p : ℝ) :=
  if endpoint k ≤ p then p-1 else small₁ k (hi (endpoint k) p)

def upper₂ (k p : ℝ) :=
  if endpoint k ≤ p then p^2-2*p+(endpoint k)^2*(1/5-k/3+k^2/7)/mass k
  else small₂ k (hi (endpoint k) p)

theorem le_upper₁ (k : ℝ) (hp : 0 ≤ p) : I₁ k p ≤ upper₁ k p := by
  unfold upper₁ small₁
  split
  · exact (I₁_large ‹_›).le
  next h =>
    rw [← I₁_small k (hi_mem _ _)]
    exact I₁_mono k (by simpa [min_eq_left (le_of_not_ge h)] using le_hi (endpoint_pos k) hp)

theorem le_upper₂ (k : ℝ) (hp : 0 ≤ p) : I₂ k p ≤ upper₂ k p := by
  unfold upper₂ small₂
  split
  · exact (I₂_large ‹_›).le
  next h =>
    rw [← I₂_small k (hi_mem _ _)]
    exact I₂_mono k (by simpa [min_eq_left (le_of_not_ge h)] using le_hi (endpoint_pos k) hp)

def roundedCost (k a q r τ : ℝ) :=
  upper₂ k a + (q-a)*(upper₁ k q + upper₁ k a) -
    2*τ*(q-endpoint k*r^2)*small₁ k r + (τ^2-2*τ)*small₂ k r

theorem le_roundedCost (k τ : ℝ) (ha : 0 < a) (hq : a < q) {r : ℝ} (hr : r ∈ unitI) :
    cost k a q (endpoint k*r^2) τ ≤ roundedCost k a q r τ := by
  rw [cost, roundedCost, I₁_small k hr, I₂_small k hr]
  exact add_le_add (sub_le_sub (add_le_add (le_upper₂ k ha.le)
    (mul_le_mul_of_nonneg_left (add_le_add (le_upper₁ k (ha.trans hq).le)
      (le_upper₁ k ha.le)) (sub_nonneg.mpr hq.le))) le_rfl) le_rfl

end Axis
end Segments
