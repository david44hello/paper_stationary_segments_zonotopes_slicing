-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.AxisTable

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false
namespace Axis

/-! Eliminating the support by interpolation and taking the minimum. -/

theorem zStar_pos : 0 < zStar := by norm_num [zStar]

theorem Row.interpolate (u : Row) (i : Bracket) (ρ : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    u.β*(ρ-d)+u.line i z ≤ u.value z ρ := by
  unfold value
  apply add_le_add le_rfl
  split
  next he =>
    have h0 : u.line i 0 ≤ u.g₀ := le_maxUp (fun j => u.line j 0) i
    have h1 : u.line i zStar ≤ u.gStar := le_maxUp (fun j => u.line j zStar) i
    rw [← sub_le_iff_le_add',le_div_iff₀ zStar_pos]
    have ha := mul_le_mul_of_nonneg_right h0 (sub_nonneg.mpr he)
    have hb := mul_le_mul_of_nonneg_right h1 hz
    rw [u.line_shift i z 0]
    rw [u.line_shift i zStar 0] at hb
    linarith only [ha,hb]
  next he =>
    rw [u.line_shift i z zStar]
    exact add_le_add (le_maxUp (fun j => u.line j zStar) i)
      (mul_le_mul_of_nonneg_right (le_maxUp _ _) (sub_nonneg.mpr (le_of_not_ge he)))

theorem Row.value_eq (u : Row) (z ρ : ℝ) : u.value z ρ = u.β*(ρ-d) +
    (u.g₀ + (u.gStar-u.g₀)*min z zStar/zStar + u.gPrime*max (z-zStar) 0) := by
  rw [value]
  split
  next he =>
    rw [min_eq_left he,max_eq_right (sub_nonpos.mpr he),mul_zero,add_zero]
  next he =>
    have h := le_of_not_ge he
    rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),mul_div_cancel_right₀ _ zStar_pos.ne']
    ring

theorem Row.value_mono (u : Row) {z z' ρ ρ' : ℝ} (hz : z ≤ z') (hρ : ρ ≤ ρ') :
    u.value z ρ ≤ u.value z' ρ' := by
  rw [u.value_eq,u.value_eq]
  exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right hρ _) u.hβ)
    (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_min hz le_rfl) (sub_nonneg.mpr u.g₀_le)) zStar_pos.le))
      (mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right hz _) le_rfl) u.gPrime_nn))

theorem r_axis_le_row (z ρ : ℝ) (i : Fin 17) : r_axis z ρ ≤ (rows i).value z ρ :=
  Finset.inf'_le (fun j => (rows j).value z ρ) (Finset.mem_univ i)

theorem r_axis_mono {z z' ρ ρ' : ℝ} (hz : z ≤ z') (hρ : ρ ≤ ρ') :
    r_axis z ρ ≤ r_axis z' ρ' :=
  Finset.le_inf' _ _ fun i _ => (r_axis_le_row z ρ i).trans ((rows i).value_mono hz hρ)

/-- A normalized direction on a general symmetric three-dimensional base.
The only moment hypotheses are the stated moments of L and the direction. -/
theorem Moments.axis {Q : Set Space} {L : Space → ℝ} {z ρ : ℝ} (h : Moments Q L (ρ-d) z)
    (p : Direction) (hmean : avg Q (fun x => p x ^ 2) = 1) :
    test Q L p ≤ r_axis z ρ := by
  obtain ⟨T,hp⟩ := normal_exists h.body hmean
  obtain ⟨i,hi⟩ := bracket_exists (h.toWeight.support hp)
  have hz : 0 ≤ z := by
    have hn := Chord.Stats.average_nonneg h.body
      (fun x _ => sq_nonneg (L x-D))
    have he : (fun x => (L x-D)^2) = (fun x => L x^2 - 2*D*L x + D^2) := by
      ext x
      ring
    have h2 := h.toWeight.int p (fun l _ => l^2) (by fun_prop)
    have h1 := h.toWeight.int p (fun l _ => 2*D*l) (by fun_prop)
    have hh := h.toWeight.int p (fun l _ => l^2-2*D*l) (by fun_prop)
    rw [he,Chord.Forward.avg_add hh (integrableOn_const h.body.compact.measure_lt_top.ne),
      Chord.Forward.avg_sub h2 h1,Chord.Forward.avg_const h.body,Chord.Forward.avg_mul,
      h.mean,h.sq] at hn
    linarith
  exact Finset.le_inf' _ _ fun j _ =>
    ((rows j).test_le_line i h hp hi).trans ((rows j).interpolate i ρ hz)

end Axis
end Segments
