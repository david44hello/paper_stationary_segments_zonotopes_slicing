-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.CapDefs

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false
open Set MeasureTheory
namespace Cap

/-! Supporting lines and right limits for the survival root. -/

variable {h : ℕ} {G : ℝ → ℝ} {M w r : ℝ}

/-- Scalar hypotheses for the tail argument. The last two fields are the
layer cake identities on any interval containing the support. -/
structure TailLaw (h : ℕ) (G : ℝ → ℝ) (M w : ℝ) : Prop where
  peak : 0 ≤ M
  zero : G 0 = 1
  nn : ∀ x, 0 ≤ G x
  anti : Antitone G
  vanish : ∀ x, M < x → G x = 0
  root : ConcaveOn ℝ (Icc 0 M) (fun x => G x ^ ((h : ℝ)⁻¹))
  mean : ∀ U, M ≤ U → (∫ x in (0 : ℝ)..U, G x) = 1
  moment : ∀ U, M ≤ U → 2 * (∫ x in (0 : ℝ)..U, x * G x) - 1 = w

/-- The largest forward secant slope lies below every backward secant slope. -/
theorem tail_supporting_line {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Icc 0 M) g) (hr : r ∈ Ioo 0 M)
    (hz : g 0 = 1) (hlt : g r < 1) :
    ∃ t a : ℝ, 0 < t ∧ 0 ≤ a ∧ a < r ∧ g r = 1 - t * (r - a) ∧
      ∀ x ∈ Icc 0 M, g x ≤ 1 - t * (x - a) := by
  let A := (fun z => (g z - g r) / (z - r)) '' Ioc r M
  have ne : A.Nonempty := ⟨_, M, ⟨hr.2, le_rfl⟩, rfl⟩
  have upper (x : ℝ) (hx : 0 ≤ x) (hxr : x < r) :
      ∀ y ∈ A, y ≤ (g r - g x) / (r - x) := by
    rintro _ ⟨z, hz', rfl⟩
    exact hg.slope_anti_adjacent ⟨hx, hxr.le.trans hr.2.le⟩
      ⟨hr.1.le.trans hz'.1.le, hz'.2⟩ hxr hz'.1
  let u := sSup A
  have bound : BddAbove A := ⟨_, upper 0 le_rfl hr.1⟩
  have line (x : ℝ) (hx : x ∈ Icc 0 M) : g x ≤ g r + u * (x - r) := by
    rcases lt_trichotomy x r with hxr | rfl | hrx
    · have hu : u ≤ (g r - g x) / (r - x) := csSup_le ne (upper x hx.1 hxr)
      linarith only [(le_div_iff₀ (sub_pos.mpr hxr)).mp hu]
    · simp
    · have hu : (g x - g r) / (x - r) ≤ u :=
        le_csSup bound ⟨x, ⟨hrx, hx.2⟩, rfl⟩
      linarith only [(div_le_iff₀ (sub_pos.mpr hrx)).mp hu]
  have hz' := line 0 ⟨le_rfl, (hr.1.trans hr.2).le⟩
  rw [hz] at hz'
  have ht : 0 < -u := pos_of_mul_pos_left
    (show 0 < -u * r by linarith only [hz', hlt]) hr.1.le
  let a := r - (1 - g r) / (-u)
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_iff₀ ht).mpr (by linarith only [hz']))
  have har : a < r := sub_lt_self _ (div_pos (sub_pos.mpr hlt) ht)
  have eq : g r = 1 - -u * (r - a) := by
    dsimp only [a]
    rw [sub_sub_cancel, mul_div_cancel₀ _ ht.ne', sub_sub_cancel]
  refine ⟨-u, a, ht, ha, har, eq, fun x hx => ?_⟩
  linarith only [line x hx, eq]

theorem TailLaw.one_le_peak (H : TailLaw h G M w) : 1 ≤ M := by
  calc
    1 = ∫ x in (0 : ℝ)..M, G x := (H.mean M le_rfl).symm
    _ ≤ ∫ _ in (0 : ℝ)..M, (1 : ℝ) :=
      intervalIntegral.integral_mono_on H.peak H.anti.intervalIntegrable
        intervalIntegrable_const (fun x hx => (H.anti hx.1).trans_eq H.zero)
    _ = M := by simp

/-- The supporting line dominates the survival up to its zero, and the
survival vanishes after that zero. -/
theorem TailLaw.support (H : TailLaw h G M w) (hh : 2 ≤ h)
    (hr : r ∈ Ioo 0 M) (hlt : G r < 1) :
    ∃ t a : ℝ, 0 < t ∧ 0 ≤ a ∧ a < r ∧ G r = (1 - t * (r - a)) ^ h ∧
      M ≤ a + 1 / t ∧ ∀ x ∈ Icc a (a + 1 / t), G x ≤ (1 - t * (x - a)) ^ h := by
  let g := fun x => G x ^ ((h : ℝ)⁻¹)
  have gp (x : ℝ) : 0 ≤ g x := Real.rpow_nonneg (H.nn x) _
  have power (x : ℝ) : g x ^ h = G x := Real.rpow_inv_natCast_pow (H.nn x) (by omega)
  have gz : g 0 = 1 := by simp [g, H.zero]
  have glt : g r < 1 := by
    by_contra! hge
    exact hlt.not_ge ((one_le_pow₀ hge).trans_eq (power r))
  obtain ⟨t, a, ht, ha, har, eq, hl⟩ := tail_supporting_line H.root hr gz glt
  refine ⟨t, a, ht, ha, har, (power r).symm.trans (congrArg (· ^ h) eq), ?_, ?_⟩
  · have e := (gp M).trans (hl M ⟨H.peak, le_rfl⟩)
    rw [← sub_le_iff_le_add', le_div_iff₀ ht]
    linarith only [e]
  intro x hx
  rcases le_or_gt x M with hxm | hxm
  · rw [← power x]
    exact pow_le_pow_left₀ (gp x) (hl x ⟨ha.trans hx.1, hxm⟩) h
  · rw [H.vanish x hxm]
    have e := (le_div_iff₀ ht).mp (show x - a ≤ 1 / t by linarith only [hx.2])
    exact pow_nonneg (by linarith only [e]) _

/-- A bound on the right of a level also holds at the level itself.
Concavity along a chord suffices even at zero. -/
theorem TailLaw.le_of_right (H : TailLaw h G M w) (hh : 2 ≤ h)
    (hr : r ∈ Ico 0 M) {b : ℝ} (hb : ∀ x, r < x → G x ≤ b) : G r ≤ b := by
  let g := fun x => G x ^ ((h : ℝ)⁻¹)
  have gp (x : ℝ) : 0 ≤ g x := Real.rpow_nonneg (H.nn x) _
  have power (x : ℝ) : g x ^ h = G x := Real.rpow_inv_natCast_pow (H.nn x) (by omega)
  have cl : IsClosed {u : ℝ | ((1 - u) * g r) ^ h ≤ b} :=
    isClosed_le (by fun_prop) continuous_const
  have sub : Ioc (0 : ℝ) 1 ⊆ {u : ℝ | ((1 - u) * g r) ^ h ≤ b} := by
    intro u hu
    let x := (1 - u) * r + u * M
    have hxu : r < x := by
      dsimp only [x]
      linarith only [mul_pos hu.1 (sub_pos.mpr hr.2)]
    have he : (1 - u) * g r + u * g M ≤ g x :=
      H.root.2 ⟨hr.1, hr.2.le⟩ ⟨H.peak, le_rfl⟩ (sub_nonneg.mpr hu.2) hu.1.le
        (by ring)
    have le : (1 - u) * g r ≤ g x := (le_add_of_nonneg_right (mul_nonneg hu.1.le (gp M))).trans he
    exact (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hu.2) (gp r)) le h).trans
      ((power x).le.trans (hb x hxu))
  have sub' := closure_minimal sub cl
  rw [closure_Ioc zero_ne_one] at sub'
  have he : ((1 - (0 : ℝ)) * g r) ^ h ≤ b := sub' (left_mem_Icc.mpr zero_le_one)
  simpa only [sub_zero, one_mul, power] using he

end Cap
end Segments
