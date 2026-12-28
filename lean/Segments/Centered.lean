-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.ChordStats

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace Chord.Stats
open Forward
variable {h : ℕ} {Q : Set (Vec h)} {m r : Vec h → ℝ} {b δ : ℝ}

/-- Evaluate any cubic in the centered, normalized width. -/
theorem cubic (hd : Data Q m r b) (hb : 0 < b) (a c d e : ℝ) :
    avg Q (fun x => a + c * (R Q r x-1) + d * (R Q r x-1)^2 + e * (R Q r x-1)^3) =
      a + d * z Q r + e * w Q r := by
  have ha : IntegrableOn (fun _ => a) Q := integrableOn_const hd.body.compact.measure_lt_top.ne
  have hi : IntegrableOn (fun x => c * (R Q r x-1)) Q :=
    int_data hd (fun _ _ y => c * (y / avg Q r-1)) (by fun_prop)
  have hj : IntegrableOn (fun x => d * (R Q r x-1)^2) Q :=
    int_data hd (fun _ _ y => d * (y / avg Q r-1)^2) (by fun_prop)
  have hk : IntegrableOn (fun x => e * (R Q r x-1)^3) Q :=
    int_data hd (fun _ _ y => e * (y / avg Q r-1)^3) (by fun_prop)
  have h₁ : IntegrableOn (fun x => a + c * (R Q r x-1)) Q := ha.add hi
  have h₂ : IntegrableOn (fun x => a + c * (R Q r x-1) + d * (R Q r x-1)^2) Q := h₁.add hj
  rw [avg_add h₂ hk, avg_add h₁ hj, avg_add ha hi, avg_const hd.body, avg_mul, avg_mul, avg_mul,
    mean_zero hb hd, mul_zero, add_zero]
  rfl

theorem radius_sq (hd : Data Q m r b) (hb : 0 < b) :
    avg Q (fun x => r x ^ 2) = (avg Q r)^2 * (1 + z Q r) := by
  have hp := avg_r_pos hb hd
  have he : (fun x => r x ^ 2) = (fun x => (avg Q r)^2 + (2*(avg Q r)^2) * (R Q r x - 1) +
      (avg Q r)^2 * (R Q r x - 1)^2 + 0 * (R Q r x - 1)^3) := by
    funext x
    unfold R
    rw [zero_mul, add_zero]
    field_simp
    ring
  rw [he, cubic hd hb]
  ring

theorem t_eq (hd : Data Q m r b) (hb : 0 < b) :
    t Q r = 1 - u Q r * (1+z Q r) := by
  rw [t, radius_sq hd hb, u]
  ring

theorem basic (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hcov : cov (band Q m r) = 1) :
    1 = s Q m r + u Q r * (1 + 3*z Q r + w Q r) := by
  have h := avg_second hd hb hK 0 0
  simp only [hcov, Matrix.one_apply_eq, Fin.cons_zero, and_self, ↓reduceIte, one_mul] at h
  have hp := avg_r_pos hb hd
  have hr (x : Vec _) : R Q r x * (r x ^ 2 / 3) =
      u Q r + (3*u Q r)*(R Q r x-1) + (3*u Q r)*(R Q r x-1)^2 + u Q r*(R Q r x-1)^3 := by
    unfold u R
    field_simp
    ring
  have h₁ : IntegrableOn (fun x => R Q r x * (m x * m x)) Q :=
    int_data hd (fun _ v y => y/avg Q r * (v*v)) (by fun_prop)
  have h₂ : IntegrableOn (fun x => R Q r x * (r x ^ 2 / 3)) Q :=
    int_data hd (fun _ _ y => y/avg Q r * (y^2/3)) (by fun_prop)
  simp_rw [mul_add] at h
  rw [avg_add h₁ h₂] at h
  simp_rw [hr] at h
  rw [cubic hd hb] at h
  simp only [← sq] at h
  unfold s
  linarith only [h]

theorem mean_mass (hd : Data Q m r b) (hδ : ∀ x ∈ Q, 1-δ ≤ R Q r x) :
    (1-δ) * avg Q (fun x => m x ^ 2) ≤ s Q m r := by
  rw [← avg_mul]
  refine avg_mono hd.body (int_data hd (fun _ v _ => (1-δ)*v^2) (by fun_prop))
    (int_data hd (fun _ v y => y / avg Q r * v^2) (by fun_prop)) ?_
  exact fun x hx => mul_le_mul_of_nonneg_right (hδ x hx) (sq_nonneg _)

theorem reciprocal (hd : Data Q m r b) (hb : 0 < b) (hδ : ∀ x ∈ Q, 1-δ ≤ R Q r x)
    (hlt : δ < 1) : W Q r ≤ z Q r / (1-δ) := by
  have hi : IntegrableOn (R Q r) Q := int_data hd (fun _ _ y => y/avg Q r) (by fun_prop)
  have h₁ : IntegrableOn (fun x => 1/R Q r x + R Q r x) Q := (int_reciprocal hb hd).add hi
  have h₂ : IntegrableOn (fun x => (1-δ)⁻¹ * (R Q r x-1)^2) Q :=
    int_data hd (fun _ _ y => (1-δ)⁻¹ * (y/avg Q r-1)^2) (by fun_prop)
  have htwo : IntegrableOn (fun _ => (2:ℝ)) Q := integrableOn_const hd.body.compact.measure_lt_top.ne
  have hle : avg Q (fun x => 1/R Q r x + R Q r x) ≤
      avg Q (fun x => 2 + (1-δ)⁻¹*(R Q r x-1)^2) := by
    refine avg_mono hd.body h₁ (htwo.add h₂) ?_
    intro x hx
    have hp := sub_pos.mpr hlt
    have hR := hp.trans_le (hδ x hx)
    calc
      _ = 2 + (R Q r x - 1)^2 / R Q r x := by field_simp; ring
      _ ≤ 2 + (R Q r x - 1)^2 / (1-δ) := by gcongr; exact hδ x hx
      _ = _ := by ring
  have hrec : IntegrableOn (fun x => 1 / R Q r x) Q := int_reciprocal hb hd
  rw [avg_add hrec hi, avg_add htwo h₂, avg_const hd.body, avg_mul,
    mean hb hd] at hle
  unfold W z R
  unfold R at hle
  conv_rhs => rw [div_eq_inv_mul]
  linarith only [hle]

theorem third_lower (hd : Data Q m r b) (hb : 0 < b)
    (hδ : ∀ x ∈ Q, 1-δ ≤ R Q r x) (hp : 0 < δ) :
    z Q r ^ 2 / δ - δ*z Q r ≤ w Q r := by
  let a := z Q r / δ
  have he : 0 ≤ avg Q (fun x => δ*a^2 + (a^2-2*δ*a)*(R Q r x-1) +
      (δ-2*a)*(R Q r x-1)^2 + 1*(R Q r x-1)^3) := by
    apply average_nonneg hd.body
    intro x hx
    have h := mul_nonneg (show 0 ≤ R Q r x-1+δ by linarith [hδ x hx])
      (sq_nonneg (R Q r x-1-a))
    linarith only [h]
  rw [cubic hd hb] at he
  unfold a at he
  field_simp at he ⊢
  linarith only [he]

end Chord.Stats
end Segments
