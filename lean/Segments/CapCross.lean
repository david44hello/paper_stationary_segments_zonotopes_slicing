-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.CapDefs

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
namespace Cap

variable {D k : ℝ → ℝ} {B T t : ℝ}

/-- Two vanishing moments of a signed difference of survival functions. -/
structure Balance (D : ℝ → ℝ) (T : ℝ) : Prop where
  int : IntegrableOn D (Ioc 0 T)
  int_id : IntegrableOn (fun x => x * D x) (Ioc 0 T)
  zero : (∫ x in Ioc 0 T, D x) = 0
  first : (∫ x in Ioc 0 T, x * D x) = 0

theorem Balance.affine (H : Balance D T) (p q : ℝ) :
    IntegrableOn (fun x => (p * x + q) * D x) (Ioc 0 T) ∧
    (∫ x in Ioc 0 T, (p * x + q) * D x) = 0 := by
  simp_rw [add_mul, mul_assoc]
  have h1 := H.int_id.const_mul p
  have h2 := H.int.const_mul q
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, H.zero, H.first]
  ring

/-- One sign change and two vanishing moments force equality almost everywhere. -/
theorem Balance.eq_zero (H : Balance D T)
    (hleft : ∀ x ∈ Ioc 0 T, x < t → 0 ≤ D x)
    (hright : ∀ x ∈ Ioc 0 T, t < x → D x ≤ 0) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 T), D x = 0 := by
  obtain ⟨hi, he⟩ := H.affine (-1) t
  have hp : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] (fun x => (-1 * x + t) * D x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change 0 ≤ (-1 * x + t) * D x
    rcases lt_trichotomy x t with h|rfl|h
    · exact mul_nonneg (by linarith) (hleft x hx h)
    · simp
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (hright x hx h)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hp hi).mp he,
    Measure.ae_ne _ t] with x hx hxt
  exact (mul_eq_zero.mp hx).resolve_left (by intro e; apply hxt; linarith)

/-- Convex functions on the ray are integrable on bounded intervals, even
if the value at the left endpoint jumps. Use slopes to an external point. -/
theorem int_of_convex (hk : ConvexOn ℝ (Ici 0) k) (hT : 0 ≤ T) :
    IntegrableOn k (Ioc 0 T) := by
  let b := T + 1
  have hb : b ∈ Ici (0 : ℝ) := by change 0 ≤ T + 1; linarith
  have hmono : MonotoneOn (slope k b) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact (hk.monotoneOn_slope_lt hb).mono (fun _ hx => ⟨hx.1, hx.2.trans_lt
      (lt_add_one T)⟩)
  have hi : IntervalIntegrable (fun x => slope k b x * (x - b) + k b) volume 0 T :=
    (hmono.intervalIntegrable.mul_continuousOn (by fun_prop)).add intervalIntegrable_const
  apply Integrable.congr ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hi)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx' : x ≠ b := (hx.2.trans_lt (lt_add_one T)).ne
  simp only [slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr hx'), sub_add_cancel]

/-- On either side of the secant the error has precisely the required sign. -/
private theorem secant_product (hk : ConvexOn ℝ (Ici 0) k) (ht : 0 ≤ t) (htB : t < B)
    {x : ℝ} (hx : 0 ≤ x)
    (hleft : x < t → 0 ≤ D x)
    (hmiddle : t < x → x ≤ B → D x ≤ 0)
    (hright : B < x → 0 ≤ D x) :
    let p := (k B - k t) / (B - t)
    (p * x + (k t - p * t)) * D x ≤ k x * D x := by
  intro p
  have ht' : t ∈ Ici (0 : ℝ) := ht
  have hB' : B ∈ Ici (0 : ℝ) := ht.trans htB.le
  have hx' : x ∈ Ici (0 : ℝ) := hx
  rcases lt_trichotomy x t with h|rfl|h
  · have he : (k x - k t) / (x - t) ≤ p :=
      hk.secant_mono ht' hx' hB' h.ne htB.ne' (h.trans htB).le
    have hi := (div_le_iff_of_neg (sub_neg.mpr h)).mp he
    exact mul_le_mul_of_nonneg_right (by linarith) (hleft h)
  · exact le_of_eq (by ring)
  rcases le_or_gt x B with h'|h'
  · have he : (k x - k t) / (x - t) ≤ p :=
      hk.secant_mono ht' hx' hB' h.ne' htB.ne' h'
    have hi := (div_le_iff₀ (sub_pos.mpr h)).mp he
    exact mul_le_mul_of_nonpos_right (by linarith) (hmiddle h h')
  · have he : p ≤ (k x - k t) / (x - t) :=
      hk.secant_mono ht' hB' hx' htB.ne' h.ne' h'.le
    have hi := (le_div_iff₀ (sub_pos.mpr h)).mp he
    exact mul_le_mul_of_nonneg_right (by linarith) (hright h')

theorem Balance.convex (H : Balance D T) (ht : t ∈ Icc 0 B)
    (hleft : ∀ x ∈ Ioc 0 T, x < t → 0 ≤ D x)
    (hmiddle : ∀ x ∈ Ioc 0 T, t < x → x ≤ B → D x ≤ 0)
    (hright : ∀ x ∈ Ioc 0 T, B < x → 0 ≤ D x)
    (hk : ConvexOn ℝ (Ici 0) k) (hi : IntegrableOn (fun x => k x * D x) (Ioc 0 T)) :
    0 ≤ ∫ x in Ioc 0 T, k x * D x := by
  rcases ht.2.eq_or_lt with he|hlt
  · subst t
    have hp : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] D := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, Measure.ae_ne _ B] with x hx hn
      exact hn.lt_or_gt.elim (hleft x hx) (hright x hx)
    have he := (integral_eq_zero_iff_of_nonneg_ae hp H.int).mp H.zero
    have h0 : (fun x => k x * D x) =ᵐ[volume.restrict (Ioc 0 T)] (fun _ => 0) := by
      filter_upwards [he] with x hx
      simp [show D x = 0 from hx]
    rw [integral_congr_ae h0, integral_zero]
  · let p := (k B - k t) / (B - t)
    obtain ⟨hi', he⟩ := H.affine p (k t - p * t)
    refine he.ge.trans (integral_mono_ae hi' hi ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact secant_product hk ht.1 hlt hx.1.le (hleft x hx) (hmiddle x hx) (hright x hx)

end Cap
end Segments
