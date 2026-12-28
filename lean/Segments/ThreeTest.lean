-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.ThreeTestInterval
public import Segments.ThreeTestGain

@[expose] public section
noncomputable section
namespace Segments
namespace ThreeTest

set_option autoImplicit false

-- Soundness of the dimension-three verifier.
open Set Three Subdivision

variable {d : Bounds} {c t z u W α F3 F5 : ℝ} {C : Mat 2}

private theorem first_bound (A : Estimates c t z u W α C F3 F5)
    (H : Encloses d c t z u W F3 F5) : d.uL*d.F3L ≤ 1 := by
  have h₀ : 0 ≤ 3/2*z*(1+z) := by have := A.hz; positivity
  have h₁ : 0 ≤ F3 := by linarith only [h₀,A.hz,A.excess]
  have h₂ : u*F3 ≤ 1 := sub_nonneg.mp A.s0
  have h₃ := (mul_le_mul_of_nonneg_left H.f3l H.ul0).trans
    ((mul_le_mul_of_nonneg_right H.ul h₁).trans h₂)
  exact_mod_cast h₃

/-- Soundness with independently certified bounds, allowing reuse of endpoint data. -/
theorem test_sound (A : Estimates c t z u W α C F3 F5)
    (H : Encloses d c t z u W F3 F5) (hLoss : LossAt C z)
    (htest : test d = true) : False := by
  simp only [test, Bool.and_eq_true_iff, Bool.or_eq_true_iff, decide_eq_true_eq] at htest
  obtain ⟨hr, htest⟩ := htest
  obtain ⟨hB,hs⟩ := shift_bounds A H
  have hl := hs.trans (A.shift_le _ H.delta)
  obtain ⟨hR,hF⟩ := reverse_bounds A H hB hl
  obtain ⟨hf,hf',ha⟩ := clip_bounds A H hB hs hr
  rcases htest with ((((h | h) | h) | h) | h) | h
  · exact h.not_ge (first_bound A H)
  · have h₀ := T_bound A H (F := 0) (by norm_num) (by simpa using A.alpha_nonneg)
    rw [sub_zero] at h₀
    exact h.not_ge h₀
  · exact ((Rat.cast_pos (K := ℝ)).mpr h).not_ge (hR.trans hF)
  · have hX := H.ul.trans ((le_div_iff₀ A.posDef.det_pos).mpr A.det_le)
    refine gainTest_false A.posDef hLoss H.zu H.ul0 hX ?_ ?_ hR hF h
    · push_cast
      linarith only [H.tl0,hB]
    · push_cast
      linarith only [H.tl,hl]
  · exact h.not_ge (T_bound A H hf' ha)
  · exact h.not_ge (P_bound A H hB hl hf hf' ha)

section Matched

variable (A : Estimates c t z u W α C
    (Cap.F 2 c (1/3) (2/3) 3) (Cap.F 2 c (1/3) (2/3) 5))
include A

theorem passEnds_sound {a b : ℝ} {e f : Endpt} {l r : ℚ} (hLoss : LossAt C z)
    (ha : e.Valid a) (hb : f.Valid b) (hc : c ∈ Icc a b)
    (hl : 0 ≤ l) (ht : t ∈ Icc (l : ℝ) r) (hp : passEnds e f l r = true) : False := by
  have hr : r ≤ 1/2 := of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1
  exact test_sound A (bounds_enclose A ha hb hc hl hr ht) hLoss hp

/-- A passing leaf cannot contain the given point of the contradiction branch. -/
theorem pass_sound {p : Rect} (hLoss : LossAt C z) (hi : p.Inside c t)
    (hr : p.Range) (hp : pass p = true) : False := by
  have hab : p.a ≤ p.b := by exact_mod_cast hi.1.1.trans hi.1.2
  exact passEnds_sound A hLoss (endpoint_valid ⟨hr.1,hab.trans hr.2.1⟩)
    (endpoint_valid ⟨hr.1.trans hab,hr.2.1⟩) hi.1 hr.2.2.1 hi.2 hp

end Matched

/-- Adapter for Three.LossInput, preserving the actual base and width. -/
def lossData : Three.LossData := fun Q _ r _ _ => LossAt (cov Q) (Chord.Stats.z Q r)

/-- The coverage interface also admits an external subdivision certificate. -/
def Coverage : Prop :=
  ∀ {c t : ℝ}, c ∈ Icc 0 1 → t ∈ Icc (3/40) (1/2) →
    ∃ p : Rect, p.Inside c t ∧ p.Range ∧ pass p = true

theorem coverage_of_tree {dir : Rect → Bool} {k : ℕ}
    (h : tree pass dir k start = true) : Coverage := by
  intro c t hc ht
  exact exists_leaf h (c := c) (y := t)
    (by simpa [Rect.Inside,start] using And.intro hc ht)
    (by norm_num [Rect.Range,start])

theorem verifier_of_coverage (h : Coverage) : Three.Verifier lossData := by
  intro Q m r b c _ _ _ A hLoss
  obtain ⟨p,hi,hr,hp⟩ := h (Ioc_subset_Icc_self A.param) ⟨A.t_gt.le,A.t_lt.le⟩
  exact pass_sound A hLoss hi hr hp

theorem verifier_of_tree {dir : Rect → Bool} {k : ℕ}
    (h : tree pass dir k start = true) : Three.Verifier lossData :=
  verifier_of_coverage (coverage_of_tree h)

theorem verifier (h : verified = true) : Three.Verifier lossData :=
  verifier_of_tree (dir := direction) (k := 38) h

end ThreeTest
end Segments
