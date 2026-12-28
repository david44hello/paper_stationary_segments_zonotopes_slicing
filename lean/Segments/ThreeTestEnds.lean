-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.ThreeTestDefs
public import Segments.Three

@[expose] public section
noncomputable section
namespace Segments
namespace ThreeTest

set_option autoImplicit false

-- Endpoint values and interval enclosures.
open Set Three

/-- Only W may be an overestimate. These conditions also allow external
tables with independently certified endpoint entries. -/
structure Endpt.Valid (e : Endpt) (a : ℝ) : Prop where
  param : a ∈ Icc 0 1
  P : (e.P : ℝ) = Cap.P 2 a
  m : (e.m : ℝ) = Cap.m 2 a
  second : 1+(e.z : ℝ) = Cap.F 2 a (1/3) (2/3) 2
  third : (e.F3 : ℝ) = Cap.F 2 a (1/3) (2/3) 3
  fifth : (e.F5 : ℝ) = Cap.F 2 a (1/3) (2/3) 5
  reciprocal : Cap.F 2 a (1/3) (2/3) (-1)-1 ≤ (e.W : ℝ)

theorem le_ceil11 (x : ℚ) : (x : ℝ) ≤ (ceil11 x : ℝ) := by
  apply Rat.cast_le.mpr
  unfold ceil11
  rw [le_div_iff₀ (by norm_num), mul_comm]
  exact Nat.le_ceil _

theorem endpoint_valid {a : ℚ} (ha : a ∈ Icc 0 1) : (endpoint a).Valid a := by
  have hf (k : ℕ) : (Cap.Fq 2 a (1/3) (2/3) k : ℝ) = Cap.F 2 a (1/3) (2/3) k := by
    rw [Cap.cast_Fq 2 _ _ _ ha]
    push_cast
    rfl
  have hW := Cap.F_neg_one_sub_one_le_W12Rat 2 (d := 1/3) (D := 2/3)
    (Cap.cast_Pq 2 a) ha (by norm_num) (by norm_num)
  push_cast at hW
  refine ⟨⟨by exact_mod_cast ha.1, by exact_mod_cast ha.2⟩, Cap.cast_Pq 2 a,
    Cap.cast_mq 2 a, ?_, hf 3, hf 5, hW.trans (le_ceil11 _)⟩
  change 1 + ((Cap.Fq 2 a (1/3) (2/3) 2 - 1 : ℚ) : ℝ) = _
  rw [Rat.cast_sub, Rat.cast_one, hf]
  norm_num

/-- Bounds in ℝ are stated directly on the rational data of the test. -/
structure Encloses (d : Bounds) (c t z u W F3 F5 : ℝ) : Prop where
  tl0 : 0 ≤ (d.l : ℝ)
  tl : (d.l : ℝ) ≤ t
  tr : t ≤ (d.r : ℝ)
  ul0 : 0 ≤ (d.uL : ℝ)
  ul : (d.uL : ℝ) ≤ u
  ur : u ≤ (d.uR : ℝ)
  zu : z ≤ (d.z : ℝ)
  wu : W ≤ (d.W : ℝ)
  f3l : (d.F3L : ℝ) ≤ F3
  f3r : F3 ≤ (d.F3R : ℝ)
  f5l : (d.F5L : ℝ) ≤ F5
  excess : (d.E : ℝ) ≤ F3 - (1+z)
  delta : admissible c d.δ
  mass : Cap.m 2 c ≤ (d.m : ℝ)

variable {c t z u W α : ℝ} {C : Mat 2} {a b : ℝ} {e f : Endpt} {l r : ℚ}

/-- Link the model parameter in Estimates to both c endpoints, including
the increasing difference F₃ - F₂ used in the two midpoint bounds. -/
theorem bounds_enclose (A : Estimates c t z u W α C
    (Cap.F 2 c (1/3) (2/3) 3) (Cap.F 2 c (1/3) (2/3) 5))
    (ha : e.Valid a) (hb : f.Valid b) (hc : c ∈ Icc a b)
    (hl : 0 ≤ l) (hr : r ≤ 1/2) (ht : t ∈ Icc (l : ℝ) r) :
    Encloses (bounds e f l r) c t z u W
      (Cap.F 2 c (1/3) (2/3) 3) (Cap.F 2 c (1/3) (2/3) 5) := by
  have h := Ioc_subset_Icc_self A.param
  have hF (i : ℤ) := Cap.F_mono (h := 2) (by decide) (d := 1/3) (D := 2/3)
    (by norm_num) (by norm_num) i
  have h2 : Cap.F 2 c (1/3) (2/3) 2 = 1+z := by rw [model_second h, ← A.width]
  have hzl : 1+(e.z : ℝ) ≤ 1+z :=
    ha.second.le.trans (((hF 2) ha.param h hc.1).trans h2.le)
  have hzu : 1+z ≤ 1+(f.z : ℝ) :=
    h2.ge.trans (((hF 2) h hb.param hc.2).trans hb.second.ge)
  have hz0 : 0 < 1+(e.z : ℝ) := by
    rw [ha.second, model_second ha.param]
    have hv : 0 ≤ Cap.v 2 a :=
      (Cap.v_zero 2).symm.le.trans (Cap.v_mono (by decide : 0 < 2)
        (left_mem_Icc.mpr zero_le_one) ha.param ha.param.1)
    positivity
  have hp : 0 < 1+z := by linarith only [A.hz]
  have hr' := (Rat.cast_le (K := ℝ)).mpr hr
  push_cast at hr'
  have hr0 : 0 ≤ 1-(r : ℝ) := by linarith
  have ht0 : 0 ≤ 1-t := sub_nonneg.mpr (ht.2.trans (by linarith))
  refine ⟨by change 0 ≤ (l : ℝ); exact_mod_cast hl, ht.1, ht.2, ?_, ?_, ?_,
    le_of_add_le_add_left hzu, ?_,
    ha.third.le.trans ((hF 3) ha.param h hc.1),
    ((hF 3) h hb.param hc.2).trans hb.third.ge,
    ha.fifth.le.trans ((hF 5) ha.param h hc.1), ?_, ?_,
    ((Cap.m_strictMono 2).monotoneOn h hb.param hc.2).trans hb.m.ge⟩
  · dsimp only [bounds]
    push_cast
    exact div_nonneg hr0 (hp.le.trans hzu)
  · dsimp only [bounds]
    push_cast
    rw [A.u_eq]
    exact (div_le_div_of_nonneg_left hr0 hp hzu).trans
      (div_le_div_of_nonneg_right (sub_le_sub_left ht.2 1) hp.le)
  · dsimp only [bounds]
    push_cast
    rw [A.u_eq]
    exact (div_le_div_of_nonneg_left ht0 hz0 hzl).trans
      (div_le_div_of_nonneg_right (sub_le_sub_left ht.1 1) hz0.le)
  · exact A.W_cap.trans ((sub_le_sub_right ((hF (-1)) h hb.param hc.2) 1).trans hb.reciprocal)
  · dsimp only [bounds]
    rw [Rat.cast_sub, Rat.cast_add, Rat.cast_one, ha.third, ha.second, ← h2]
    exact Cap.F3_sub_F2_mono (h := 2) (by decide) le_rfl (by norm_num) ha.param h hc.1
  · dsimp only [bounds]
    rw [Rat.cast_min]
    push_cast
    rw [ha.P]
    have hp₁ := Cap.P_pos 2 ha.param
    have hp₂ := Cap.P_pos 2 h
    refine ⟨lt_min (by norm_num) (by positivity), min_le_min le_rfl ?_⟩
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (Cap.P_antitone 2 ha.param h hc.1) (by norm_num))

end ThreeTest
end Segments
