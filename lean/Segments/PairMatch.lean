-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section
namespace Segments
namespace Pair

set_option autoImplicit false
open Set MeasureTheory Filter Topology

/-! Section 5. The primitive and its two branches. -/

variable {n : ℕ} {e a : ℝ}

def B (n : ℕ) (e : ℝ) : ℝ := (n + 1 : ℝ) * e

theorem B_pos (n : ℕ) (he : 0 < e) : 0 < B n e := by
  unfold B
  positivity

def P (n : ℕ) (e t : ℝ) : ℝ :=
  t ^ (n+1) * (B n e + e - t) / (n + 2 : ℝ)

theorem P_deriv (n : ℕ) (e t : ℝ) :
    HasDerivAt (P n e) ((B n e - t) * t^n) t := by
  have h := (((hasDerivAt_id' t).pow (n+1)).mul
    ((hasDerivAt_id' t).const_sub (B n e + e))).div_const (n + 2 : ℝ)
  convert! h using 1
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.pow_apply, pow_succ, B]
  field_simp
  ring

def inner (n : ℕ) (e y : ℝ) := P n e (B n e) - P n e (B n e - y)
def outer (n : ℕ) (e y : ℝ) := P n e (B n e) - P n e (B n e + y)

theorem inner_deriv (n : ℕ) (e y : ℝ) :
    HasDerivAt (inner n e) (y * (B n e - y)^n) y := by
  simpa [inner, Function.comp_def] using!
    ((P_deriv n e _).comp y ((hasDerivAt_id' y).const_sub (B n e))).const_sub (P n e (B n e))

theorem outer_deriv (n : ℕ) (e y : ℝ) :
    HasDerivAt (outer n e) (y * (B n e + y)^n) y := by
  simpa [outer, Function.comp_def] using!
    ((P_deriv n e _).comp y ((hasDerivAt_id' y).const_add (B n e))).const_sub (P n e (B n e))

theorem inner_cont (n : ℕ) (e : ℝ) : Continuous (inner n e) :=
  continuous_iff_continuousAt.mpr fun y => (inner_deriv n e y).continuousAt

theorem outer_cont (n : ℕ) (e : ℝ) : Continuous (outer n e) :=
  continuous_iff_continuousAt.mpr fun y => (outer_deriv n e y).continuousAt

theorem inner_strictMonoOn (n : ℕ) (e : ℝ) : StrictMonoOn (inner n e) (Icc 0 (B n e)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (inner_cont n e).continuousOn
  rw [interior_Icc]
  intro y hy
  rw [(inner_deriv n e y).deriv]
  exact mul_pos hy.1 (pow_pos (sub_pos.mpr hy.2) _)

theorem outer_strictMonoOn (n : ℕ) (he : 0 < e) : StrictMonoOn (outer n e) (Icc 0 e) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (outer_cont n e).continuousOn
  rw [interior_Icc]
  intro y hy
  rw [(outer_deriv n e y).deriv]
  exact mul_pos hy.1 (pow_pos (add_pos (B_pos n he) hy.1) _)

theorem inner_B (n : ℕ) (e : ℝ) : inner n e (B n e) = outer n e e := by
  simp [inner, outer, P]

theorem exists_match (n : ℕ) (he : 0 < e) (ha : a ∈ Icc 0 e) :
    ∃ y ∈ Icc 0 (B n e), inner n e y = outer n e a := by
  apply intermediate_value_Icc (B_pos n he).le (inner_cont n e).continuousOn
  have h := (outer_strictMonoOn n he).monotoneOn
  exact ⟨by simpa [inner, outer] using h (left_mem_Icc.mpr he.le) ha ha.1,
    (inner_B n e).symm ▸ h ha (right_mem_Icc.mpr he.le) ha.2⟩

/-- The increasing solution of the matching equation, including both endpoints. -/
def g (n : ℕ) (e a : ℝ) : ℝ := by
  classical
  exact if h : 0 < e ∧ a ∈ Icc 0 e then (exists_match n h.1 h.2).choose else 0

theorem g_spec (n : ℕ) (he : 0 < e) (ha : a ∈ Icc 0 e) :
    g n e a ∈ Icc 0 (B n e) ∧ inner n e (g n e a) = outer n e a := by
  rw [g, dite_eq_left (show 0 < e ∧ a ∈ Icc 0 e from ⟨he, ha⟩)]
  exact (exists_match n he ha).choose_spec

theorem g_unique (n : ℕ) (he : 0 < e) (ha : a ∈ Icc 0 e) {y : ℝ}
    (hy : y ∈ Icc 0 (B n e)) (h : inner n e y = outer n e a) : g n e a = y :=
  (inner_strictMonoOn n e).injOn (g_spec n he ha).1 hy ((g_spec n he ha).2.trans h.symm)

theorem g_zero (n : ℕ) (he : 0 < e) : g n e 0 = 0 :=
  g_unique n he (left_mem_Icc.mpr he.le) (left_mem_Icc.mpr (B_pos n he).le)
    (by simp [inner, outer])

theorem g_end (n : ℕ) (he : 0 < e) : g n e e = B n e :=
  g_unique n he (right_mem_Icc.mpr he.le) (right_mem_Icc.mpr (B_pos n he).le) (inner_B n e)

theorem g_strictMonoOn (n : ℕ) (he : 0 < e) : StrictMonoOn (g n e) (Icc 0 e) := by
  intro x hx y hy hxy
  rw [← (inner_strictMonoOn n e).lt_iff_lt (g_spec n he hx).1 (g_spec n he hy).1,
    (g_spec n he hx).2, (g_spec n he hy).2]
  exact outer_strictMonoOn n he hx hy hxy

theorem g_mem (n : ℕ) (he : 0 < e) (ha : a ∈ Ioo 0 e) : g n e a ∈ Ioo 0 (B n e) := by
  have h := g_strictMonoOn n he
  have ha' := Ioo_subset_Icc_self ha
  exact ⟨(g_zero n he) ▸ h (left_mem_Icc.mpr he.le) ha' ha.1,
    (g_end n he) ▸ h ha' (right_mem_Icc.mpr he.le) ha.2⟩

theorem g_continuousOn (n : ℕ) (he : 0 < e) : ContinuousOn (g n e) (Icc 0 e) := by
  let F : Icc (0 : ℝ) (B n e) → ℝ := fun y => inner n e y
  let G : Icc (0 : ℝ) e → Icc (0 : ℝ) (B n e) := fun x => ⟨g n e x, (g_spec n he x.2).1⟩
  have hF : Continuous F := (inner_cont n e).comp continuous_subtypeVal
  have hi : Function.Injective F := fun x y eq =>
    Subtype.ext ((inner_strictMonoOn n e).injOn x.2 y.2 eq)
  have hG : Continuous G := by
    apply (hF.isClosedEmbedding hi).isInducing.continuous_iff.mpr
    convert (outer_cont n e).comp (continuous_subtypeVal (p := (· ∈ Icc 0 e))) using 1
    exact funext fun x => (g_spec n he x.2).2
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtypeVal.comp hG)

theorem g_integral (n : ℕ) (he : 0 < e) (ha : a ∈ Icc 0 e) :
    (∫ y in (0 : ℝ)..g n e a, y * (B n e - y)^n) =
      ∫ y in (0 : ℝ)..a, y * (B n e + y)^n := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => inner_deriv n e y)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => outer_deriv n e y)
      (Continuous.intervalIntegrable (by fun_prop) _ _), (g_spec n he ha).2]
  simp [inner, outer]

theorem g_eventually (n : ℕ) (he : 0 < e) (ha : a ∈ Ioo 0 e) :
    inner n e ∘ g n e =ᶠ[𝓝 a] outer n e := by
  filter_upwards [Icc_mem_nhds ha.1 ha.2] with x hx using (g_spec n he hx).2

theorem g_deriv (n : ℕ) (he : 0 < e) (ha : a ∈ Ioo 0 e) :
    HasDerivAt (g n e)
      (a * (B n e + a)^n / (g n e a * (B n e - g n e a)^n)) a := by
  have hg := g_mem n he ha
  exact HasDerivAt.of_comp_left ((g_continuousOn n he).continuousAt (Icc_mem_nhds ha.1 ha.2))
    (inner_deriv n e _) (outer_deriv n e _) (mul_pos hg.1 (pow_pos (sub_pos.mpr hg.2) n)).ne'
    (g_eventually n he ha)

theorem g_analyticAt (n : ℕ) (he : 0 < e) (ha : a ∈ Ioo 0 e) :
    AnalyticAt ℝ (g n e) a := by
  have hg := g_mem n he ha
  have hi : AnalyticAt ℝ (inner n e) (g n e a) := by
    unfold inner P
    fun_prop
  have ho : AnalyticAt ℝ (outer n e) a := by
    unfold outer P
    fun_prop
  have hd : deriv (inner n e) (g n e a) ≠ 0 := by
    rw [(inner_deriv n e _).deriv]
    exact (mul_pos hg.1 (pow_pos (sub_pos.mpr hg.2) n)).ne'
  have h := hi.analyticAt_localInverse hd
  rw [(g_spec n he (Ioo_subset_Icc_self ha)).2] at h
  refine (h.comp ho).congr ?_
  have hc := (g_continuousOn n he).continuousAt (Icc_mem_nhds ha.1 ha.2)
  filter_upwards [g_eventually n he ha, hc.eventually
    (hi.hasStrictDerivAt.eventually_left_inverse hd)] with x hx hix
  simp only [Function.comp_apply] at hx ⊢
  rwa [← hx]

end Pair
end Segments
