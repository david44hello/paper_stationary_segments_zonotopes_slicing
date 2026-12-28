-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
theorem tail_contact {V : ℝ → ℝ} {m t a r mMax : ℝ} {h : ℕ}
    (hm : m ∈ Icc 0 mMax) (ht : 0 < t) (ha : 0 ≤ a) (har : a < r) (hr : r ≤ 1/3)
    (htm : t*(1-a) ≤ mMax) (hmr : m*r ≤ 1)
    (hmono : StrictMonoOn V (Icc 0 mMax))
    (hratio : MonotoneOn (fun s => V s / s) (Ioc 0 mMax))
    (hv : (1-a)^2*V (t*(1-a)) ≤ V m) :
    1 - (1-t*(r-a))^h ≤ 1 - (1-m*r)^h := by
  have h1a_pos : 0 < 1 - a := by linarith
  have h1a_le : 1 - a ≤ 1 := by linarith
  have hr_nonneg : 0 ≤ r := by linarith
  have h3r_nonneg : 0 ≤ 1 - 3 * r := by linarith
  have h3a_nonneg : 0 ≤ 3 - a := by linarith
  have hs2_pos : 0 < t * (1 - a) := mul_pos ht h1a_pos
  have hs1_pos : 0 < t * (1 - a) ^ 3 := mul_pos ht (pow_pos h1a_pos 3)
  have hsq_le : (1 - a) ^ 2 ≤ 1 := pow_le_one₀ h1a_pos.le h1a_le
  have hs1_eq : t * (1 - a) ^ 3 = t * (1 - a) * (1 - a) ^ 2 := by ring
  have hs1_le_s2 : t * (1 - a) ^ 3 ≤ t * (1 - a) := by
    calc
      t * (1 - a) ^ 3 = t * (1 - a) * (1 - a) ^ 2 := hs1_eq
      _ ≤ t * (1 - a) * 1 := mul_le_mul_of_nonneg_left hsq_le hs2_pos.le
      _ = t * (1 - a) := mul_one _
  have hs1_le_max : t * (1 - a) ^ 3 ≤ mMax := hs1_le_s2.trans htm
  have hs1_Ioc : t * (1 - a) ^ 3 ∈ Ioc 0 mMax := ⟨hs1_pos, hs1_le_max⟩
  have hs2_Ioc : t * (1 - a) ∈ Ioc 0 mMax := ⟨hs2_pos, htm⟩
  have hrat : V (t * (1 - a) ^ 3) / (t * (1 - a) ^ 3) ≤ V (t * (1 - a)) / (t * (1 - a)) :=
    hratio hs1_Ioc hs2_Ioc hs1_le_s2
  have hVs1 : V (t * (1 - a) ^ 3) ≤ (1 - a) ^ 2 * V (t * (1 - a)) := by
    calc
      V (t * (1 - a) ^ 3) =
          V (t * (1 - a) ^ 3) / (t * (1 - a) ^ 3) * (t * (1 - a) ^ 3) :=
        (div_mul_cancel₀ (V (t * (1 - a) ^ 3)) hs1_pos.ne').symm
      _ ≤ V (t * (1 - a)) / (t * (1 - a)) * (t * (1 - a) ^ 3) :=
        mul_le_mul_of_nonneg_right hrat hs1_pos.le
      _ = V (t * (1 - a)) / (t * (1 - a)) * (t * (1 - a) * (1 - a) ^ 2) := by
        rw [hs1_eq]
      _ = (V (t * (1 - a)) / (t * (1 - a)) * (t * (1 - a))) * (1 - a) ^ 2 :=
        (mul_assoc _ _ _).symm
      _ = V (t * (1 - a)) * (1 - a) ^ 2 := by
        rw [div_mul_cancel₀ (V (t * (1 - a))) hs2_pos.ne']
      _ = (1 - a) ^ 2 * V (t * (1 - a)) :=
        mul_comm _ _
  have hVs1_le_Vm : V (t * (1 - a) ^ 3) ≤ V m := hVs1.trans hv
  have hs1_Icc : t * (1 - a) ^ 3 ∈ Icc 0 mMax := ⟨hs1_pos.le, hs1_le_max⟩
  have hs1_le_m : t * (1 - a) ^ 3 ≤ m := (hmono.le_iff_le hs1_Icc hm).mp hVs1_le_Vm
  have hpoly : r - a ≤ (1 - a) ^ 3 * r := by
    have hid : (1 - a) ^ 3 * r - (r - a) = a * (1 - 3 * r) + a ^ 2 * r * (3 - a) := by ring
    have ht1 : 0 ≤ a * (1 - 3 * r) := mul_nonneg ha h3r_nonneg
    have ht2 : 0 ≤ a ^ 2 * r * (3 - a) :=
      mul_nonneg (mul_nonneg (sq_nonneg a) hr_nonneg) h3a_nonneg
    linarith
  have htr_le_mr : t * (r - a) ≤ m * r := by
    calc
      t * (r - a) ≤ t * ((1 - a) ^ 3 * r) := mul_le_mul_of_nonneg_left hpoly ht.le
      _ = t * (1 - a) ^ 3 * r := by ring
      _ ≤ m * r := mul_le_mul_of_nonneg_right hs1_le_m hr_nonneg
  have hbase_nonneg : 0 ≤ 1 - m * r := by linarith
  have hbase_le : 1 - m * r ≤ 1 - t * (r - a) := by linarith
  have hpow : (1 - m * r) ^ h ≤ (1 - t * (r - a)) ^ h :=
    pow_le_pow_left₀ hbase_nonneg hbase_le h
  linarith

end Segments
