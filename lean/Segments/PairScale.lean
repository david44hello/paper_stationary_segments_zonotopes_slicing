-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PairChord

@[expose] public section
noncomputable section
namespace Segments
namespace Pair

set_option autoImplicit false
open Set MeasureTheory Filter Topology

/-! Passage to the variable f of §5. The kernel is dimensionless. -/

variable {n : ℕ} {δ D d t L p : ℝ} {R m : ℝ → ℝ}

/-- The cost function to integrate against the lower-tail comparison,
with the factor p² (D δ)³ left outside. -/
def tailCost (n : ℕ) (δ t : ℝ) := kernel n (1 - t/δ)

theorem tailCost_nonneg (hn : 0 < n) (δ t : ℝ) : 0 ≤ tailCost n δ t :=
  kernel_nonneg hn _

theorem tailCost_antitone (hn : 0 < n) (hδ : 0 < δ) : Antitone (tailCost n δ) :=
  fun _ _ h => kernel_mono hn (sub_le_sub_left (div_le_div_of_nonneg_right h hδ.le) _)

theorem tailCost_zero (n : ℕ) (hδ : 0 < δ) (ht : δ ≤ t) : tailCost n δ t = 0 :=
  kernel_zero n (sub_nonpos.mpr ((one_le_div hδ).mpr ht))

theorem tailCost_continuous (hn : 0 < n) (δ : ℝ) : Continuous (tailCost n δ) :=
  (kernel_continuous hn).comp (by fun_prop : Continuous (fun t : ℝ => 1 - t/δ))

theorem integral_tailCost (n : ℕ) (hδ : 0 < δ) :
    (∫ t in Icc 0 δ, tailCost n δ t) = δ * ∫ q in Icc 0 1, Phi n q := by
  have h := intervalIntegral.integral_comp_sub_div (kernel n) (a := 0) (b := δ) hδ.ne' 1
  rw [div_self hδ.ne', sub_self, zero_div, sub_zero, smul_eq_mul,
    intervalIntegral.integral_of_le hδ.le, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at h
  exact h.trans (congrArg (δ * ·) (setIntegral_congr_fun measurableSet_Icc
    (fun _ hq => kernel_eq n hq)))

theorem integral_tailCost_of_le (n : ℕ) (hδ : 0 < δ) (ht : δ ≤ t) :
    (∫ x in Icc 0 t, tailCost n δ x) = δ * ∫ q in Icc 0 1, Phi n q := by
  rw [← integral_tailCost n hδ]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
    (Icc_subset_Icc_right ht)
  exact fun x hx => tailCost_zero n hδ (le_of_not_gt fun h => hx.2 ⟨hx.1.1, h.le⟩)

theorem deficit_eq (hD : 0 < D) (hδ : 0 < δ) (r d : ℝ) :
    (d + D*δ - r)/(D*δ) = 1 - ((r - d)/D)/δ := by
  field_simp
  ring

theorem Ray.integral_le_full (h : Ray L p R m) (hn : 2 ≤ n)
    (hD : 0 < D) (hδ : 0 < δ) (hpeak : (n + 2 : ℝ) * δ ≤ (R 0 - d)/D)
    (hmin : d ≤ R L) :
    (∫ x in Icc 0 L, x^(n-2) * ((d + D * δ - R x) * m x^2)) ≤
      p^2 * (D*δ)^3 * ∫ x in Icc 0 L, x^(n-2) * tailCost n δ ((R x - d)/D) := by
  have hB : d + D*δ + B n (D*δ) ≤ R 0 := by
    unfold B
    linarith only [(le_div_iff₀ hD).mp hpeak]
  refine (h.integral_le hn (mul_pos hD hδ) hB (by simpa)).trans_eq ?_
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  simp only [deficit_eq hD hδ, tailCost]
  ring

theorem chord_integral_le_full {h : ℕ} {b₀ : ℝ} {Q₀ : Set (Vec h)}
    {r m : Vec h → ℝ} {θ : Vec h}
    (H : Chord.Data Q₀ m r b₀) (hh : 1 ≤ h) (hp : 0 < p)
    (hL : 0 ≤ L) (hθ : ∀ t ∈ Icc 0 L, t • θ ∈ Q₀) (hD : 0 < D) (hδ : 0 < δ)
    (hpeak : δ ≤ ((r 0 / p - d)/D) / (h + 3 : ℝ)) (hmin : d ≤ b₀ / p) :
    (∫ x in Icc 0 L, x^(h-1) * ((d + D*δ - r (x • θ)/p) * m (x • θ)^2)) ≤
      p^2 * (D*δ)^3 * ∫ x in Icc 0 L,
        x^(h-1) * tailCost (h+1) δ ((r (x • θ)/p - d)/D) := by
  have h₁ : ((↑(h+1 : ℕ) : ℝ) + 2) * δ ≤ (r ((0 : ℝ) • θ) / p - d)/D := by
    rw [zero_smul, Nat.cast_add, Nat.cast_one]
    linarith only [(le_div_iff₀ (by positivity : 0 < (h + 3 : ℝ))).mp hpeak]
  have h₂ := hmin.trans (div_le_div_of_nonneg_right
    (H.width _ (hθ L (right_mem_Icc.mpr hL))) hp.le)
  simpa only [show h+1-2 = h-1 by omega] using
    (Ray.of_chord H hp hL hθ).integral_le_full (by omega : 2 ≤ h+1) hD hδ h₁ h₂

/-- The algebra in (pairdone). Here A is the uniform mean of tailCost,
and H is h times the matched cap parameter. The two comparison inputs
are the integrated radial inequality and the lower-tail bound. -/
theorem pairdone (n : ℕ) {M s u z v H I A b : ℝ}
    (hD : 0 < D) (hδ : 0 < δ) (hsmall : δ ≤ (1:ℝ)/3)
    (hb : 0 < b) (hv : 0 < v) (hH : 0 ≤ H)
    (hu : p^2 = 3*u) (hz : z = D^2 * v)
    (hrad : b * M - s ≤ p^2 * (D*δ)^3 * A)
    (htail : A ≤ H * ∫ t in Icc 0 ((1:ℝ)/3), tailCost n δ t)
    (hI : (∫ q in Icc 0 1, Phi n q) ≤ I) :
    M ≤ s/b + (9*D*δ^4/b * (H/(3*v)) * I) * u * z := by
  rw [integral_tailCost_of_le n hδ hsmall] at htail
  have hA := htail.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI hδ.le) hH)
  have hc := hrad.trans (mul_le_mul_of_nonneg_left hA (by positivity))
  rw [hu] at hc
  rw [hz, ← mul_le_mul_iff_right₀ hb]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hc hv.le, hc]

end Pair
end Segments
