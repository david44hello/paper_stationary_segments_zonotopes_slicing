-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Tail
public import Segments.CapMatch
public import Segments.PairScale

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false
open Set MeasureTheory
namespace Cap

/-! Integrating Lemma 3.1 against decreasing costs. -/

variable {h : ℕ} {Q : Set (Vec h)} {f : Vec h → ℝ} {c d δ : ℝ} {g : ℝ → ℝ}

/-- Layer integration on a finite domain with an integrable weight. -/
private theorem weighted_layers {α : Type*} [MeasureSpace α] {A : Set α} {T : ℝ}
    {u k : α → ℝ} (hA : MeasurableSet A) (hfin : volume A < ⊤)
    (hu : Measurable u) (hb : ∀ x ∈ A, u x ∈ Icc 0 T) (hk : IntegrableOn k A) :
    IntegrableOn (fun y => ∫ x in A ∩ {x | y ≤ u x}, k x) (Ioc 0 T) ∧
    (∫ x in A, u x * k x) = ∫ y in Ioc 0 T, ∫ x in A ∩ {x | y ≤ u x}, k x := by
  have : IsFiniteMeasure (volume.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hfin⟩
  let L (x : α) (y : ℝ) := if y ≤ u x then k x else 0
  have hi : Integrable (Function.uncurry L)
      ((volume.restrict A).prod (volume.restrict (Ioc 0 T))) := by
    have hs : MeasurableSet {p : α × ℝ | p.2 ≤ u p.1} :=
      measurableSet_le measurable_snd (hu.comp measurable_fst)
    exact (Integrable.comp_fst hk (volume.restrict (Ioc 0 T))).indicator hs
  have he : (fun y => ∫ x in A ∩ {x | y ≤ u x}, k x) = fun y => ∫ x in A, L x y := by
    ext y
    rw [← setIntegral_indicator (measurableSet_le measurable_const hu)]
    rfl
  rw [he]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_integral_swap (f := L) hi]
  apply setIntegral_congr_fun hA
  intro x hx
  have hl : L x = (Iic (u x)).indicator (fun _ => k x) := by
    ext y
    simp [L, indicator]
  change u x * k x = ∫ y in Ioc 0 T, L x y
  rw [hl, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
    inf_eq_right.mpr (hb x hx).2, setIntegral_const, Real.volume_real_Ioc_of_le (hb x hx).1,
    sub_zero, smul_eq_mul]

private theorem integral_cap_density (h : ℕ) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ x in Ico 0 r, (h : ℝ) * m h c * (1 - m h c * x) ^ (h - 1)) =
      1 - (1 - m h c * r) ^ h := by
  rw [← integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hr]
  have hd (x : ℝ) : HasDerivAt (fun t => 1 - (1 - m h c * t) ^ h)
      ((h : ℝ) * m h c * (1 - m h c * x) ^ (h - 1)) x := by
    convert ((((hasDerivAt_id' x).const_mul (m h c)).const_sub 1).pow h).const_sub 1 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

private theorem Matched.tail_factor (H : Matched Q f c) {x : ℝ} (hx : x ∈ Icc 0 d)
    (hs : d ≤ 1 / 3) : (1 - m h c * x) ^ (h - 1) ∈ Icc (0 : ℝ) 1 := by
  have hx' : 0 ≤ 1 - m h c * x := sub_nonneg.mpr
    ((mul_le_of_le_one_left hx.1 (tail_m_le_one h H.param)).trans
      (hx.2.trans (by linarith only [hs])))
  exact ⟨pow_nonneg hx' _, pow_le_one₀ hx'
    (sub_le_self _ (mul_nonneg (tail_m_pos h H.param).le hx.1))⟩

/-- A positive superlevel has a right endpoint r. Its preimage lies in
`{f ≤ r}`, and it contains all of [0,r), even at a jump of g. -/
private theorem Matched.tail_layer_le (H : Matched Q f c) (hd : 0 < d) (hs : d ≤ 1 / 3)
    (ha : Antitone g) (hz : ∀ x, d ≤ x → g x = 0) {y : ℝ} (hy : y ∈ Ioc 0 (g 0)) :
    volume.real (Q ∩ {x | y ≤ g (f x)}) / volume.real Q ≤
      ∫ t in Icc 0 d ∩ {x | y ≤ g x}, (h : ℝ) * m h c * (1 - m h c * t) ^ (h - 1) := by
  let A := Icc 0 d ∩ {x | y ≤ g x}
  let r := sSup A
  have h0 : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hd.le⟩, hy.2⟩
  have hub : d ∈ upperBounds A := fun _ hx => hx.1.2
  have hr0 : 0 ≤ r := le_csSup ⟨d, hub⟩ h0
  have hrd : r ≤ d := csSup_le ⟨0, h0⟩ hub
  have hsub : Q ∩ {x | y ≤ g (f x)} ⊆ {x ∈ Q | f x ≤ r} := by
    intro x hx
    refine ⟨hx.1, le_csSup ⟨d, hub⟩ ⟨⟨H.data.nonneg x hx.1, ?_⟩, hx.2⟩⟩
    by_contra! h
    exact hy.1.not_ge ((show y ≤ g (f x) from hx.2).trans_eq (hz _ h.le))
  have hleft : Ico 0 r ⊆ A := by
    intro x hx
    obtain ⟨a, ha', hxa⟩ := exists_lt_of_lt_csSup (show A.Nonempty from ⟨0, h0⟩) hx.2
    exact ⟨⟨hx.1, hx.2.le.trans hrd⟩, (show y ≤ g a from ha'.2).trans (ha hxa.le)⟩
  have hi : IntegrableOn (fun x => (h : ℝ) * m h c * (1 - m h c * x) ^ (h - 1)) A :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set inter_subset_left
  calc
    _ ≤ volume.real {x ∈ Q | f x ≤ r} / volume.real Q :=
      div_le_div_of_nonneg_right (measureReal_mono hsub
        (measure_ne_top_of_subset (fun _ hx => hx.1) H.data.body.compact.measure_lt_top.ne))
        measureReal_nonneg
    _ ≤ 1 - (1 - m h c * r) ^ h :=
      tail_inequality H.dim H.data.body H.data.meas H.data.nonneg H.data.peak
        H.data.mean (H.data.root _ le_rfl) H.param H.variance ⟨hr0, hrd.trans hs⟩
    _ ≤ _ := by
      rw [← integral_cap_density h c hr0]
      apply setIntegral_mono_set hi _ (Filter.Eventually.of_forall hleft)
      filter_upwards [ae_restrict_mem (show MeasurableSet A from
        measurableSet_Icc.inter (measurableSet_le measurable_const ha.measurable))] with x hx
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (tail_m_pos h H.param).le)
        (H.tail_factor hx.1 hs).1

/-- Lemma 3.1 integrated against a decreasing cost, keeping the cap density. -/
theorem Matched.tail_cost_weighted (H : Matched Q f c) (hd : 0 < d) (hs : d ≤ 1 / 3)
    (hn : ∀ x, 0 ≤ g x) (ha : Antitone g) (hz : ∀ x, d ≤ x → g x = 0) :
    avg Q (fun x => g (f x)) ≤ (h : ℝ) * m h c *
      ∫ t in Icc 0 d, g t * (1 - m h c * t) ^ (h - 1) := by
  let k (t : ℝ) := (h : ℝ) * m h c * (1 - m h c * t) ^ (h - 1)
  have hk : IntegrableOn k (Icc 0 d) := Continuous.integrableOn_Icc (by unfold k; fun_prop)
  obtain ⟨hi, ei⟩ := weighted_layers (T := g 0) H.data.body.compact.measurableSet
    H.data.body.compact.measure_lt_top (ha.measurable.comp H.data.meas)
    (fun x hx => ⟨hn _, ha (H.data.nonneg x hx)⟩)
    (integrableOn_const (C := (1 : ℝ)) H.data.body.compact.measure_lt_top.ne)
  obtain ⟨hj, ej⟩ := weighted_layers (T := g 0) measurableSet_Icc measure_Icc_lt_top
    ha.measurable (fun x hx => ⟨hn _, ha hx.1⟩) hk
  simp only [Function.comp_apply, mul_one, setIntegral_const, smul_eq_mul] at hi ei
  have e : (h : ℝ) * m h c * (∫ t in Icc 0 d, g t * (1 - m h c * t) ^ (h - 1)) =
      ∫ t in Icc 0 d, g t * k t := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp [k]; ring)
  rw [avg, ei, ← integral_div, e, ej]
  exact setIntegral_mono_on (hi.div_const _) hj measurableSet_Ioc
    (fun _ hy => H.tail_layer_le hd hs ha hz hy)

/-- Uniform-density version of the integrated short-tail comparison.
Antitonicity already implies measurability. -/
theorem Matched.tail_cost (H : Matched Q f c) (hd : 0 < d) (hs : d ≤ 1 / 3)
    (hn : ∀ x, 0 ≤ g x) (ha : Antitone g) (hz : ∀ x, d ≤ x → g x = 0) :
    avg Q (fun x => g (f x)) ≤ (h : ℝ) * m h c * ∫ t in Icc 0 d, g t := by
  have hm := (tail_m_pos h H.param).le
  have hi : IntegrableOn g (Icc 0 d) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hd.le).mp ha.intervalIntegrable
  refine (H.tail_cost_weighted hd hs hn ha hz).trans
    (mul_le_mul_of_nonneg_left (setIntegral_mono_on ?_ hi measurableSet_Icc ?_)
      (mul_nonneg (Nat.cast_nonneg _) hm))
  · apply Integrable.mul_bdd hi (c := 1) (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (H.tail_factor hx hs).1]
    exact (H.tail_factor hx hs).2
  · exact fun x hx => mul_le_of_le_one_right (hn x) (H.tail_factor hx hs).2

/-- The `htail` input to `Pair.pairdone` on the fixed interval [0,1/3]. -/
theorem Matched.pair_htail (H : Matched Q f c) (hδ : 0 < δ) (hs : δ ≤ 1 / 3) :
    avg Q (fun x => Pair.tailCost (h+1) δ (f x)) ≤
      (h : ℝ) * m h c * ∫ t in Icc 0 ((1 : ℝ)/3), Pair.tailCost (h+1) δ t :=
  H.tail_cost (by norm_num) le_rfl (Pair.tailCost_nonneg (Nat.succ_pos h) δ)
    (Pair.tailCost_antitone (Nat.succ_pos h) hδ)
    (fun _ hx => Pair.tailCost_zero _ hδ (hs.trans hx))

/-- The density-weighted estimate in the q variable of §5. For h = 3
the integral has the quadratic weight of equation (fourrad). -/
theorem Matched.pair_htail_weighted (H : Matched Q f c) (hδ : 0 < δ) (hs : δ ≤ 1 / 3) :
    avg Q (fun x => Pair.tailCost (h+1) δ (f x)) ≤
      (h : ℝ) * m h c * (δ * ∫ q in Icc 0 1,
        Pair.Phi (h+1) q * (1 - m h c * δ * (1 - q)) ^ (h - 1)) := by
  refine (H.tail_cost_weighted hδ hs (Pair.tailCost_nonneg (Nat.succ_pos h) δ)
    (Pair.tailCost_antitone (Nat.succ_pos h) hδ)
    (fun _ hx => Pair.tailCost_zero _ hδ hx)).trans_eq ?_
  let G (q : ℝ) := Pair.kernel (h+1) q * (1 - m h c * δ * (1 - q)) ^ (h - 1)
  have e := intervalIntegral.integral_comp_sub_div G (a := 0) (b := δ) hδ.ne' 1
  rw [div_self hδ.ne', sub_self, zero_div, sub_zero, smul_eq_mul,
    intervalIntegral.integral_of_le hδ.le, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at e
  apply congrArg ((h : ℝ) * m h c * ·)
  refine Eq.trans ?_ (e.trans (congrArg (δ * ·) ?_))
  · apply setIntegral_congr_fun measurableSet_Icc
    intro t _
    dsimp [Pair.tailCost, G]
    rw [sub_sub_cancel, mul_assoc (m h c) δ, mul_div_cancel₀ _ hδ.ne']
  · apply setIntegral_congr_fun measurableSet_Icc
    intro q hq
    dsimp [G]
    rw [Pair.kernel_eq _ hq]

/-- Equation (pairdone) with all cap inputs discharged. -/
theorem Matched.pairdone (H : Matched Q f c) {D p M s u z I b : ℝ}
    (hD : 0 < D) (hδ : 0 < δ) (hs : δ ≤ 1 / 3) (hb : 0 < b)
    (hu : p^2 = 3*u) (hz : z = D^2 * v h c)
    (hrad : b * M - s ≤ p^2 * (D*δ)^3 * avg Q (fun x => Pair.tailCost (h+1) δ (f x)))
    (hI : (∫ q in Icc 0 1, Pair.Phi (h+1) q) ≤ I) :
    M ≤ s/b + (9*D*δ^4/b * ((h : ℝ) * m h c / (3 * v h c)) * I) * u * z := by
  have hv : 0 < v h c := H.variance.symm ▸ H.data.pos
  exact Pair.pairdone (h+1) hD hδ hs hb hv
    (mul_nonneg (Nat.cast_nonneg h) (tail_m_pos h H.param).le) hu hz hrad
    (H.pair_htail hδ hs) hI

/-- The weighted radial inequality, including (fourrad) at h = 3. -/
theorem Matched.pair_radial_weighted (H : Matched Q f c) {D p M s u b : ℝ}
    (hD : 0 < D) (hδ : 0 < δ) (hs : δ ≤ 1 / 3) (hu : p^2 = 3*u)
    (hrad : b * M - s ≤ p^2 * (D*δ)^3 * avg Q (fun x => Pair.tailCost (h+1) δ (f x))) :
    b * M ≤ s + u * (3 * (h : ℝ) * m h c * D^3 * δ^4 *
      ∫ q in Icc 0 1, Pair.Phi (h+1) q * (1 - m h c * δ * (1 - q)) ^ (h - 1)) := by
  have hi := hrad.trans (mul_le_mul_of_nonneg_left (H.pair_htail_weighted hδ hs)
    (by positivity))
  rw [hu] at hi
  rw [add_comm, ← sub_le_iff_le_add]
  exact hi.trans_eq (by ring)

/-- The form used for unpaired outer chords in dimension three. Here
e = b - d, so the deficit b - R is e - D f. -/
theorem Matched.tail_cost_deficit (H : Matched Q f c) {D e z : ℝ}
    (hD : 0 < D) (he : 0 < e) (hs : e / D ≤ 1 / 3) (hv : z = D^2 * v h c)
    (hn : ∀ x, 0 ≤ g x) (ha : Monotone g) (hz : ∀ x, x ≤ 0 → g x = 0) :
    avg Q (fun x => g (e - D * f x)) ≤ (3 * z / D^3) * ∫ a in Icc 0 e, g a := by
  have hp := div_pos he hD
  have hi := H.tail_cost (g := fun t => g (e - D * t)) hp hs (fun _ => hn _)
    (fun _ _ h => ha (sub_le_sub_left (mul_le_mul_of_nonneg_left h hD.le) _))
    (fun t ht => hz _ (sub_nonpos.mpr ((div_le_iff₀' hD).mp ht)))
  have eq := intervalIntegral.integral_comp_sub_mul g (a := 0) (b := e/D) hD.ne' e
  rw [mul_div_cancel₀ _ hD.ne', sub_self, mul_zero, sub_zero, smul_eq_mul,
    intervalIntegral.integral_of_le hp.le, intervalIntegral.integral_of_le he.le,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at eq
  rw [eq, ← mul_assoc] at hi
  refine hi.trans (mul_le_mul_of_nonneg_right ?_
    (setIntegral_nonneg measurableSet_Icc fun x _ => hn x))
  rw [hv]
  exact (mul_le_mul_of_nonneg_right (h_mul_m_le_three_mul_v h H.param)
    (inv_nonneg.mpr hD.le)).trans_eq (by field_simp)

end Cap
end Segments
