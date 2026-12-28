-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false
namespace Axis

/-! The bounded quadratic envelope and its secant on [a,q]. -/

def put (p s : ℝ) : ℝ := max (p-s) 0
def call (p s : ℝ) : ℝ := max (s-p) 0
def delta (a q s : ℝ) : ℝ := (call a s - call q s) / (q-a)

def opt (M t : ℝ) : ℝ := min M (max t 0)
def phi (M t : ℝ) : ℝ := 2*t*opt M t - opt M t ^ 2

def psi (M b a q s : ℝ) : ℝ :=
  max (phi M (b*(q-s))) (phi M (b*(q-a)) * ((q-s)/(q-a)))

variable {M b a q e s l : ℝ}

theorem opt_mem (hM : 0 ≤ M) (t : ℝ) : opt M t ∈ Icc 0 M :=
  ⟨le_min hM (le_max_right _ _), min_le_left _ _⟩

theorem le_phi (hl : l ∈ Icc 0 M) (t : ℝ) : 2*t*l-l^2 ≤ phi M t := by
  unfold phi opt
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht, min_eq_right (hl.1.trans hl.2)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ht hl.1]
  rw [max_eq_left ht]
  rcases le_total M t with hm | hm
  · rw [min_eq_left hm]
    nlinarith [sq_nonneg (M-l), mul_nonneg (sub_nonneg.mpr hl.2) (sub_nonneg.mpr hm)]
  rw [min_eq_right hm]
  nlinarith [sq_nonneg (t-l)]

theorem phi_nonneg (hM : 0 ≤ M) (t : ℝ) : 0 ≤ phi M t := by
  simpa using le_phi (show (0:ℝ) ∈ Icc 0 M from ⟨le_rfl,hM⟩) t

theorem continuous_psi (M b a q : ℝ) : Continuous (psi M b a q) := by
  unfold psi phi opt
  fun_prop

theorem convex_psi (hM : 0 ≤ M) (b a q : ℝ) : ConvexOn ℝ univ (psi M b a q) := by
  apply ConvexOn.sup
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ u v hu hv huv
    simp only [smul_eq_mul]
    let t := b*(q-(u*x+v*y))
    let L := opt M t
    have hL := opt_mem hM t
    change 2*t*L-L^2 ≤ _
    calc
      _ = u*(2*(b*(q-x))*L-L^2)+v*(2*(b*(q-y))*L-L^2) := by
        dsimp [t]
        linear_combination -(2*b*q*L-L^2) * huv
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_phi hL _) hu)
        (mul_le_mul_of_nonneg_left (le_phi hL _) hv)
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ u v hu hv huv
    simp only [smul_eq_mul]
    apply le_of_eq
    linear_combination -(phi M (b*(q-a))*q/(q-a)) * huv

theorem delta_low (hs : s ≤ a) (ha : a < q) : delta a q s = 0 := by
  simp [delta, call, max_eq_right (sub_nonpos.mpr hs),
    max_eq_right (sub_nonpos.mpr (hs.trans ha.le))]

theorem delta_mid (hs : a ≤ s) (hs' : s ≤ q) :
    delta a q s = (s-a)/(q-a) := by
  simp [delta, call, max_eq_left (sub_nonneg.mpr hs), max_eq_right (sub_nonpos.mpr hs')]

theorem delta_high (hs : q ≤ s) (ha : a < q) : delta a q s = 1 := by
  rw [delta, call, call, max_eq_left (sub_nonneg.mpr (ha.le.trans hs)),
    max_eq_left (sub_nonneg.mpr hs), show s-a-(s-q) = q-a by ring,
    div_self (sub_pos.mpr ha).ne']

theorem delta_mono (ha : a < q) : Monotone (delta a q) := by
  intro x y hxy
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr ha.le)
  unfold call
  rcases le_total y q with hy | hy
  · rw [max_eq_right (sub_nonpos.mpr hy), max_eq_right (sub_nonpos.mpr (hxy.trans hy))]
    exact sub_le_sub (max_le_max (sub_le_sub_right hxy a) le_rfl) le_rfl
  rw [max_eq_left (sub_nonneg.mpr hy), max_eq_left (sub_nonneg.mpr (ha.le.trans hy))]
  rcases le_total x a with hx | hx
  · rw [max_eq_right (sub_nonpos.mpr hx)]
    linarith [le_max_right (x-q) 0]
  rw [max_eq_left (sub_nonneg.mpr hx)]
  linarith [le_max_left (x-q) 0]

theorem lower_psi (ha : a < q) (hl : l ∈ Icc 0 M) (b s : ℝ) :
    2*b*l*put q s - (1-delta a q s)*l^2 ≤ psi M b a q s := by
  rcases le_total s a with hs | hs
  · rw [delta_low hs ha, put, max_eq_left (sub_nonneg.mpr (hs.trans ha.le))]
    apply le_max_of_le_left
    linarith only [le_phi hl (b*(q-s))]
  rcases le_total s q with hs' | hs'
  · rw [delta_mid hs hs', put, max_eq_left (sub_nonneg.mpr hs')]
    apply le_max_of_le_right
    calc
      _ = (2*(b*(q-a))*l-l^2)*((q-s)/(q-a)) := by
        have := sub_pos.mpr ha
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_phi hl _)
        (div_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr ha.le))
  rw [delta_high hs' ha, put, max_eq_right (sub_nonpos.mpr hs')]
  simpa [psi] using (phi_nonneg (hl.1.trans hl.2) (b*(q-s))).trans
    (le_max_left _ (phi M (b*(q-a))*((q-s)/(q-a))))

def majorant (M b a q e τ s : ℝ) : ℝ :=
  2*b*M*τ*put e s + b^2 * (put a s ^ 2 + (q-a)*(put q s + put a s)
    - 2*τ*(q-e)*put e s + (τ^2-2*τ)*put e s ^ 2)

theorem upper_psi (hM : 0 ≤ M) (hb : 0 < b) (ha : a < q) (he : e ≤ a)
    {τ : ℝ} (hτ : 0 ≤ τ) (s : ℝ) : psi M b a q s ≤ majorant M b a q e τ s := by
  have hp := sub_pos.mpr ha
  unfold psi majorant put
  rcases le_total s a with hs | hs
  · rw [max_eq_left (sub_nonneg.mpr hs), max_eq_left (sub_nonneg.mpr (hs.trans ha.le))]
    let W := max (e-s) 0
    have hw : W * (e-s) = W^2 := by
      unfold W
      rcases le_total (e-s) 0 with h | h <;>
        simp [h, pow_two]
    have hbound (l : ℝ) (hl : l ≤ M) :
        2*(b*(q-s))*l - l^2 ≤ 2*b*M*τ*W+b^2*((a-s)^2+(q-a)*(q-s+(a-s))-
          2*τ*(q-e)*W+(τ^2-2*τ)*W^2) := by
      have hW : 0 ≤ W := le_max_right _ _
      have hmul := mul_nonneg (mul_nonneg (mul_nonneg hb.le hτ) hW) (sub_nonneg.mpr hl)
      nlinarith only [sq_nonneg (b*(q-s-τ*W)-l), hmul,
        congrArg (fun x => b^2*τ*x) hw]
    apply max_le
    · exact hbound _ (min_le_left _ _)
    · let L := opt M (b*(q-a))
      apply le_trans _ (hbound L (min_le_left _ _))
      change (2*(b*(q-a))*L-L^2)*_ ≤ _
      field_simp
      nlinarith only [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hs)]
  rw [max_eq_right (sub_nonpos.mpr (he.trans hs)), max_eq_right (sub_nonpos.mpr hs)]
  rcases le_total s q with hs' | hs'
  · rw [max_eq_left (sub_nonneg.mpr hs')]
    have hsq (t : ℝ) : phi M t ≤ t^2 := by
      unfold phi
      nlinarith [sq_nonneg (t-opt M t)]
    apply max_le
    · nlinarith only [hsq (b*(q-s)), mul_nonneg (mul_nonneg (sq_nonneg b)
        (sub_nonneg.mpr hs')) (sub_nonneg.mpr hs)]
    · apply le_trans (mul_le_mul_of_nonneg_right (hsq (b*(q-a)))
        (div_nonneg (sub_nonneg.mpr hs') hp.le))
      apply le_of_eq
      field_simp
      ring
  rw [max_eq_right (sub_nonpos.mpr hs')]
  have hn : b*(q-s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr hs')
  have hz : phi M (b*(q-s)) = 0 := by simp [phi, opt, max_eq_right hn, min_eq_right hM]
  simpa [hz] using mul_nonpos_of_nonneg_of_nonpos (phi_nonneg hM (b*(q-a)))
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs') hp.le)

end Axis
end Segments
