-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs
public import Segments.PolarDefs

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

open Filter
open scoped Topology

/-! ### Tent bounds and continuity of mixed moments -/

namespace Polar

theorem tent_left {s x : ℝ} (hs : -1 < s) (hu : s ≤ 1) (hx : x ≤ s) :
    tent s x = (1+x)/(1+s) := by
  rw [tent, ite_eq_right (ne_of_gt hs)]
  split
  · subst s
    norm_num
  · rename_i hn
    have hs' := hu.lt_of_ne hn
    rw [min_eq_left]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

theorem tent_right {s x : ℝ} (hl : -1 ≤ s) (hs : s < 1) (hx : s ≤ x) :
    tent s x = (1-x)/(1-s) := by
  rw [tent]
  split
  · subst s
    norm_num
  · rename_i hn
    have hs' := hl.lt_of_ne (Ne.symm hn)
    rw [ite_eq_right hs.ne, min_eq_right]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

theorem tent_in_unit {s x : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (hx : x ∈ Icc (-1 : ℝ) 1) : tent s x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hl, hu⟩ := hs
  obtain ⟨ha, hb⟩ := hx
  by_cases h : s = -1
  · subst s
    simp only [tent, ite_true, mem_Icc]
    constructor <;> linarith
  have hsl := hl.lt_of_ne (Ne.symm h)
  rcases le_total x s with hxs | hsx
  · rw [tent_left hsl hu hxs]
    exact ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩
  by_cases h' : s = 1
  · subst s
    norm_num [tent]
    constructor <;> linarith
  have hsu := hu.lt_of_ne h'
  rw [tent_right hl hsu hsx]
  exact ⟨div_nonneg (by linarith) (by linarith),
    (div_le_one (by linarith)).mpr (by linarith)⟩

/-- A formula with no singular denominators for fixed interior x. -/
theorem tent_clamped {x s : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1) :
    tent s x = (1+x)/(1+max s x) * ((1-x)/(1-min s x)) := by
  obtain ⟨ha, hb⟩ := hx
  rcases le_total x s with h | h
  · rw [tent_left (ha.trans_le h) hs.2 h, max_eq_left h, min_eq_right h,
      div_self (by linarith : 1-x ≠ 0), mul_one]
  · rw [tent_right hs.1 (h.trans_lt hb) h, max_eq_right h, min_eq_left h,
      div_self (by linarith : 1+x ≠ 0), one_mul]

theorem continuousOn_tent_knot {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ContinuousOn (fun s => tent s x) (Icc (-1 : ℝ) 1) := by
  refine ContinuousOn.congr (f := fun s => (1+x)/(1+max s x) * ((1-x)/(1-min s x))) ?_
    (fun _ hs => tent_clamped hx hs)
  refine ContinuousOn.mul (ContinuousOn.div continuousOn_const (by fun_prop) ?_)
    (ContinuousOn.div continuousOn_const (by fun_prop) ?_)
  · intro s _
    linarith [hx.1, le_max_right s x]
  · intro s _
    linarith [hx.2, min_le_right s x]

theorem continuous_tent_graph (s : ℝ) : Continuous (tent s) := by
  unfold tent
  split_ifs <;> fun_prop

theorem measurable_tent : Measurable (fun p : ℝ × ℝ => tent p.1 p.2) := by
  unfold tent
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) (by fun_prop) ?_
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) (by fun_prop)
    (by fun_prop)

theorem ae_interior : ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1), x ∈ Ioo (-1 : ℝ) 1 := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ioo

theorem mem_cube {n : ℕ} {s : Fin n → ℝ} :
    s ∈ cube n ↔ ∀ k, s k ∈ Icc (-1 : ℝ) 1 := by
  simp [cube, Pi.le_def, forall_and]

/-- A mixed moment of a block of n tents, with the paper's factor 1/n. -/
def block (n i : ℕ) (s : Fin n → ℝ) : ℝ :=
  (∫ x in Icc (-1 : ℝ) 1, x ^ i * ∏ k, tent (s k) x) / (n : ℝ)

theorem norm_bound {n : ℕ} (i : ℕ) {s : Fin n → ℝ} (hs : s ∈ cube n)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖x ^ i * ∏ k, tent (s k) x‖ ≤ 1 := by
  rw [norm_mul, norm_pow, norm_prod]
  refine (mul_le_of_le_one_right (by positivity)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) ?_)).trans (pow_le_one₀ (norm_nonneg _) ?_)
  · intro k _
    have ht := tent_in_unit (mem_cube.mp hs k) hx
    rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  · rwa [Real.norm_eq_abs, abs_le]

theorem continuousOn_block (n i : ℕ) : ContinuousOn (block n i) (cube n) := by
  refine ContinuousOn.div_const (continuousOn_of_dominated (bound := fun _ => (1 : ℝ))
    ?_ ?_ (integrable_const _) ?_) _
  · intro s _
    exact (show Continuous (fun x => x ^ i * ∏ k, tent (s k) x) from
      (continuous_id.pow i).mul (continuous_finsetProd _ fun k _ => continuous_tent_graph _)
      ).aestronglyMeasurable
  · intro s hs
    exact (ae_restrict_mem measurableSet_Icc).mono fun _ hx => norm_bound i hs hx
  · filter_upwards [ae_interior] with x hx
    exact continuousOn_const.mul (continuousOn_finsetProd _ fun k _ =>
      (continuousOn_tent_knot hx).comp (continuous_apply k).continuousOn
        (fun _ hs => mem_cube.mp hs k))

end Polar

/-! ### Integration over independent blocks of knots -/

namespace Polar
variable {ν : Measure ℝ} [IsFiniteMeasure ν] {m n : ℕ}

abbrev joint (ν : Measure ℝ) (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => ν

theorem ae_cube (hν : ∀ᵐ s ∂ν, s ∈ Icc (-1 : ℝ) 1) (n : ℕ) :
    ∀ᵐ s ∂joint ν n, s ∈ cube n := by
  simp_rw [mem_cube]
  exact eventually_all.mpr fun k =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => ν) (i := k)).eventually hν

theorem integrable_of_continuousOn {f : (Fin n → ℝ) → ℝ}
    (hν : ∀ᵐ s ∂ν, s ∈ Icc (-1 : ℝ) 1) (hf : ContinuousOn f (cube n)) :
    Integrable f (joint ν n) := by
  have h : IntegrableOn f (cube n) (joint ν n) := hf.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_cube hν n)] at h

/-- Take expectations in a single moment by Fubini and independence of the slots. -/
theorem integral_block (hν : ∀ᵐ s ∂ν, s ∈ Icc (-1 : ℝ) 1)
    {g : ℝ → ℝ} (hg : ∀ x ∈ Ioo (-1 : ℝ) 1, g x = ∫ s, tent s x ∂ν)
    (n i : ℕ) :
    ∫ s, block n i s ∂joint ν n = (∫ x in Icc (-1 : ℝ) 1, x ^ i * g x ^ n) / (n : ℝ) := by
  let F (s : Fin n → ℝ) (x : ℝ) := x ^ i * ∏ k, tent (s k) x
  have hF : Integrable (Function.uncurry F)
      ((joint ν n).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
    refine Integrable.of_bound ?_ 1 ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact (measurable_snd.pow_const i).mul (Finset.measurable_prod _ fun k _ =>
        measurable_tent.comp (f := fun p : (Fin n → ℝ) × ℝ => (p.1 k, p.2)) (by fun_prop))
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_cube hν n),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with p hp hx
      exact norm_bound i hp hx
  unfold block
  rw [integral_div, integral_integral_swap hF]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_interior] with x hx
  dsimp only [F]
  rw [integral_const_mul, hg x hx]
  congr 1
  simpa using (integral_fintype_prod_eq_pow (ι := Fin n) (μ := ν) (fun s => tent s x))

/-- Product of two functions of disjoint consecutive blocks of coordinates. -/
def tensor (f : (Fin m → ℝ) → ℝ) (g : (Fin n → ℝ) → ℝ)
    (s : Fin (m+n) → ℝ) : ℝ :=
  f (s ∘ Fin.castAdd n) * g (s ∘ Fin.natAdd m)

theorem continuousOn_tensor {f : (Fin m → ℝ) → ℝ} {g : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f (cube m)) (hg : ContinuousOn g (cube n)) :
    ContinuousOn (tensor f g) (cube (m+n)) := by
  refine ContinuousOn.mul (hf.comp (by unfold Function.comp; fun_prop) ?_)
    (hg.comp (by unfold Function.comp; fun_prop) ?_)
  · exact fun _ hs => mem_cube.mpr fun k => mem_cube.mp hs _
  · exact fun _ hs => mem_cube.mpr fun k => mem_cube.mp hs _

theorem integral_tensor (ν : Measure ℝ) [IsFiniteMeasure ν]
    (f : (Fin m → ℝ) → ℝ) (g : (Fin n → ℝ) → ℝ) :
    ∫ s, tensor f g s ∂joint ν (m+n) =
      (∫ t, f t ∂joint ν m) * ∫ u, g u ∂joint ν n := by
  let e : Fin m ⊕ Fin n ≃ Fin (m+n) := finSumFinEquiv
  have h₁ := (measurePreserving_piCongrLeft (fun _ : Fin (m+n) => ν) e).symm
  have h₂ := measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ν)
  exact (h₁.integral_comp' (fun s => f (fun k => s (.inl k)) * g (fun k => s (.inr k)))).trans
    ((h₂.integral_comp' (fun p => f p.1 * g p.2)).trans (integral_prod_mul f g))

/-- Integral invariance under relabeling the knots. -/
theorem integral_perm (ν : Measure ℝ) [IsFiniteMeasure ν] (σ : Equiv.Perm (Fin n))
    (f : (Fin n → ℝ) → ℝ) :
    ∫ s, f (s ∘ σ) ∂joint ν n = ∫ s, f s ∂joint ν n :=
  (measurePreserving_piCongrLeft (fun _ : Fin n => ν) σ).symm.integral_comp' f

def triple (a b i j k : ℕ) := tensor (block 1 i) (tensor (block a j) (block b k))

theorem continuousOn_triple (a b i j k : ℕ) :
    ContinuousOn (triple a b i j k) (cube (1+(a+b))) :=
  continuousOn_tensor (continuousOn_block _ _)
    (continuousOn_tensor (continuousOn_block _ _) (continuousOn_block _ _))

theorem integral_triple (hν : ∀ᵐ s ∂ν, s ∈ Icc (-1 : ℝ) 1)
    {g : ℝ → ℝ} (hg : ∀ x ∈ Ioo (-1 : ℝ) 1, g x = ∫ s, tent s x ∂ν)
    (a b i j k : ℕ) :
    ∫ s, triple a b i j k s ∂joint ν (1+(a+b)) =
      polarM1 i g * (((∫ x in Icc (-1 : ℝ) 1, x ^ j * g x ^ a) / (a : ℝ)) *
        ((∫ x in Icc (-1 : ℝ) 1, x ^ k * g x ^ b) / (b : ℝ))) := by
  unfold triple
  rw [integral_tensor, integral_tensor, integral_block hν hg, integral_block hν hg,
    integral_block hν hg]
  simp only [polarM1, pow_one, Nat.cast_one, div_one]

theorem raw_eq (s : Fin 5 → ℝ) :
    polarRaw (tent ∘ s) =
      14 * (triple 1 3 2 2 0 s - triple 2 2 2 1 1 s) -
      5 * (triple 1 3 0 4 0 s - 2 * triple 2 2 0 1 3 s + triple 1 3 0 2 2 s) := by
  simp only [polarRaw, polarM1, polarM2, polarM3, triple, tensor, block,
    Function.comp_apply, Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty,
    mul_one, Nat.cast_one, div_one, Nat.cast_ofNat, ← mul_assoc]
  rfl

theorem continuousOn_raw :
    ContinuousOn (fun s => polarRaw (tent ∘ s)) (cube 5) := by
  simp_rw [raw_eq]
  exact (continuousOn_const.mul ((continuousOn_triple 1 3 2 2 0).sub
    (continuousOn_triple 2 2 2 1 1))).sub (continuousOn_const.mul
      (((continuousOn_triple 1 3 0 4 0).sub
        (continuousOn_const.mul (continuousOn_triple 2 2 0 1 3))).add
          (continuousOn_triple 1 3 0 2 2)))

theorem integral_raw (hν : ∀ᵐ s ∂ν, s ∈ Icc (-1 : ℝ) 1)
    {g : ℝ → ℝ} (hg : ∀ x ∈ Ioo (-1 : ℝ) 1, g x = ∫ s, tent s x ∂ν) :
    ∫ s, polarRaw (tent ∘ s) ∂joint ν 5 = planarGap g := by
  have h a b i j k := integrable_of_continuousOn hν (continuousOn_triple a b i j k)
  have h₁ := (h 1 3 2 2 0).sub (h 2 2 2 1 1)
  have h₂ := (h 1 3 0 4 0).sub ((h 2 2 0 1 3).const_mul 2)
  simp_rw [raw_eq]
  erw [integral_sub (h₁.const_mul 14) ((h₂.add (h 1 3 0 2 2)).const_mul 5),
    integral_const_mul, integral_const_mul, integral_sub (h 1 3 2 2 0) (h 2 2 2 1 1),
    integral_add h₂ (h 1 3 0 2 2), integral_sub (h 1 3 0 4 0) ((h 2 2 0 1 3).const_mul 2),
    integral_const_mul, integral_triple hν hg 1 3 2 2 0, integral_triple hν hg 2 2 2 1 1,
    integral_triple hν hg 1 3 0 4 0, integral_triple hν hg 2 2 0 1 3,
    integral_triple hν hg 1 3 0 2 2]
  simp only [planarGap, polarM1, polarM2, polarM3,
    Nat.cast_one, Nat.cast_ofNat, div_one, pow_succ, pow_zero, one_mul, ← mul_assoc]
  ring

end Polar

/-! ### Symmetrization, Fubini and the closed cube -/

open Polar

theorem polarRaw_diag (g : ℝ → ℝ) : polarRaw (fun _ => g) = planarGap g := by
  unfold polarRaw planarGap
  ring

theorem polarB_diag (g : ℝ → ℝ) : polarB (fun _ => g) = planarGap g := by
  unfold polarB
  change (∑ _ : Equiv.Perm (Fin 5), polarRaw (fun _ => g)) / 120 = planarGap g
  rw [polarRaw_diag]
  norm_num [Fintype.card_perm, Nat.factorial]

theorem polarB_perm (f : Fin 5 → ℝ → ℝ) (τ : Equiv.Perm (Fin 5)) :
    polarB (f ∘ τ) = polarB f := by
  unfold polarB
  exact congrArg (· / 120) (Equiv.sum_comp (Equiv.mulLeft τ)
    (fun σ : Equiv.Perm (Fin 5) => polarRaw (f ∘ σ)))

theorem polarTent_perm (s : Fin 5 → ℝ) (τ : Equiv.Perm (Fin 5)) :
    polarTent (s ∘ τ) = polarTent s :=
  polarB_perm (tent ∘ s) τ

/-- Scaling the five inputs independently, for passing to unnormalized tents. -/
theorem polarRaw_scale (c : Fin 5 → ℝ) (f : Fin 5 → ℝ → ℝ) :
    polarRaw (fun i x => c i * f i x) = (∏ i, c i) * polarRaw f := by
  have h₁ (i : ℕ) (a : ℝ) (u : ℝ → ℝ) :
      polarM1 i (fun x => a * u x) = a * polarM1 i u := by
    unfold polarM1
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have h₂ (i : ℕ) (a b : ℝ) (u v : ℝ → ℝ) :
      polarM2 i (fun x => a * u x) (fun x => b * v x) = a*b * polarM2 i u v := by
    unfold polarM2
    rw [← mul_div_assoc, ← integral_const_mul]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have h₃ (i : ℕ) (a b d : ℝ) (u v w : ℝ → ℝ) :
      polarM3 i (fun x => a * u x) (fun x => b * v x) (fun x => d * w x) =
        a*b*d * polarM3 i u v w := by
    unfold polarM3
    rw [← mul_div_assoc, ← integral_const_mul]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  simp only [polarRaw, h₁, h₂, h₃]
  rw [show (∏ i, c i) = c 0 * (c 1 * (c 2 * (c 3 * c 4))) by
    simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rfl]
  ring

theorem polarB_scale (c : Fin 5 → ℝ) (f : Fin 5 → ℝ → ℝ) :
    polarB (fun i x => c i * f i x) = (∏ i, c i) * polarB f := by
  unfold polarB
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h := polarRaw_scale (c ∘ σ) (f ∘ σ)
  rw [show (∏ i, (c ∘ σ) i) = ∏ i, c i from Equiv.prod_comp σ c] at h
  exact h

/-- Four equal arguments reduce the 120 assignments to the five positions of the
exceptional input. This uses permutation symmetry alone. -/
theorem polarB_four_eq (f g : ℝ → ℝ) :
    5 * polarB ![f, f, f, f, g] =
      ∑ k : Fin 5, polarRaw (fun i => if i = k then g else f) := by
  let v (k i : Fin 5) := if i = k then g else f
  have hv (k : Fin 5) (σ : Equiv.Perm (Fin 5)) : v k ∘ σ = v (σ.symm k) := by
    ext i x
    simp only [v, Function.comp_apply, ← Equiv.eq_symm_apply]
  have he (k : Fin 5) : polarB (v k) = polarB (v 4) := by
    have h := polarB_perm (v 4) (Equiv.swap k 4)
    rwa [hv, Equiv.symm_swap, Equiv.swap_apply_right] at h
  have hd : ![f, f, f, f, g] = v 4 := by
    funext i
    fin_cases i <;> rfl
  rw [hd, show 5 * polarB (v 4) = ∑ k, polarB (v k) by simp [he]]
  unfold polarB
  rw [← Finset.sum_div, Finset.sum_comm]
  have hp (σ : Equiv.Perm (Fin 5)) :
      (∑ k, polarRaw (v k ∘ σ)) = ∑ k, polarRaw (v k) := by
    simp_rw [hv]
    exact Equiv.sum_comp σ.symm (fun k => polarRaw (v k))
  simp_rw [hp]
  change (∑ _ : Equiv.Perm (Fin 5), ∑ k, polarRaw (v k)) / 120 = ∑ k, polarRaw (v k)
  norm_num [Fintype.card_perm, Nat.factorial]

theorem polarTent_four_eq (s t : ℝ) :
    5 * polarTent ![s, s, s, s, t] =
      ∑ k : Fin 5, polarRaw (fun i => if i = k then tent t else tent s) := by
  rw [polarTent, show tent ∘ ![s, s, s, s, t] = ![tent s, tent s, tent s, tent s, tent t] by
    funext i
    fin_cases i <;> rfl]
  exact polarB_four_eq _ _

theorem Polar.continuousOn_perm_raw (σ : Equiv.Perm (Fin 5)) :
    ContinuousOn (fun s => polarRaw ((tent ∘ s) ∘ σ)) (cube 5) := by
  exact continuousOn_raw.comp (f := fun s => s ∘ σ)
    (by unfold Function.comp; fun_prop) (fun _ hs => mem_cube.mpr fun _ => mem_cube.mp hs _)

/-- Joint continuity includes repeated knots and both endpoint knots. -/
theorem continuousOn_polarTent : ContinuousOn polarTent (cube 5) :=
  ContinuousOn.div_const (continuousOn_finsetSum _ fun σ _ => continuousOn_perm_raw σ) _

/-- Fubini for the symmetric polarization. No regularity hypothesis on g is needed. -/
theorem planarGap_eq_integral_polarTent {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ∀ᵐ s ∂ν, s ∈ Icc (-1 : ℝ) 1) {g : ℝ → ℝ}
    (hg : ∀ x ∈ Ioo (-1 : ℝ) 1, g x = ∫ s, tent s x ∂ν) :
    planarGap g = ∫ s, polarTent s ∂Measure.pi (fun _ : Fin 5 => ν) := by
  have hp (σ : Equiv.Perm (Fin 5)) :
      ∫ s, polarRaw ((tent ∘ s) ∘ σ) ∂joint ν 5 = planarGap g :=
    (integral_perm ν σ (fun t => polarRaw (tent ∘ t))).trans (integral_raw hν hg)
  unfold polarTent polarB
  rw [integral_div, integral_finsetSum _ (fun σ _ =>
    integrable_of_continuousOn hν (continuousOn_perm_raw σ))]
  simp_rw [hp]
  norm_num [Fintype.card_perm, Nat.factorial]

theorem polarTent_nonneg (h : PolarNonneg) {s : Fin 5 → ℝ} (hs : s ∈ cube 5) :
    0 ≤ polarTent s := by
  let U := Set.univ.pi (fun _ : Fin 5 => Ioo (-1 : ℝ) 1)
  have hcl : closure U = cube 5 := by
    unfold U
    rw [closure_pi_set]
    ext t
    simp [cube, Pi.le_def, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  have hn (t : Fin 5 → ℝ) (ht : t ∈ U) : 0 ≤ polarTent t := by
    rw [← polarTent_perm t (Tuple.sort t)]
    exact h _ (Tuple.monotone_sort t) fun i => ht _ (mem_univ _)
  exact le_on_closure hn continuousOn_const (hcl.symm ▸ continuousOn_polarTent) (hcl.symm ▸ hs)

theorem planarGap_nonneg_of_mixture (h : PolarNonneg)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ∀ᵐ s ∂ν, s ∈ Icc (-1 : ℝ) 1)
    {g : ℝ → ℝ} (hg : ∀ x ∈ Ioo (-1 : ℝ) 1, g x = ∫ s, tent s x ∂ν) :
    0 ≤ planarGap g := by
  rw [planarGap_eq_integral_polarTent hν hg]
  exact integral_nonneg_of_ae ((ae_cube hν 5).mono fun _ hs => polarTent_nonneg h hs)

/-! ### Reflection of the horizontal coordinate -/

namespace Polar

theorem reflect_integral (f : ℝ → ℝ) :
    (∫ x in Icc (-1 : ℝ) 1, f (-x)) = ∫ x in Icc (-1 : ℝ) 1, f x := by
  simpa only [neg_neg, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc] using
    (intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f)

theorem reflect_tent (s x : ℝ) : tent (-s) x = tent s (-x) := by
  by_cases h : s = -1
  · subst s
    norm_num [tent, sub_eq_add_neg]
  by_cases h' : s = 1
  · subst s
    norm_num [tent, sub_eq_add_neg]
  simp [tent, h, h', neg_eq_iff_eq_neg, sub_eq_add_neg, min_comm]

theorem reflect_m1 (i : ℕ) (a : ℝ) :
    polarM1 i (tent (-a)) = (-1)^i * polarM1 i (tent a) := by
  unfold polarM1
  rw [← reflect_integral (fun x => x^i * tent (-a) x), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [reflect_tent, neg_neg, neg_pow x, mul_assoc]

theorem reflect_m2 (i : ℕ) (a b : ℝ) :
    polarM2 i (tent (-a)) (tent (-b)) = (-1)^i * polarM2 i (tent a) (tent b) := by
  unfold polarM2
  rw [← reflect_integral (fun x => x^i * tent (-a) x * tent (-b) x),
    ← mul_div_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [reflect_tent, neg_neg, neg_pow x, mul_assoc]

theorem reflect_m3 (i : ℕ) (a b c : ℝ) :
    polarM3 i (tent (-a)) (tent (-b)) (tent (-c)) =
      (-1)^i * polarM3 i (tent a) (tent b) (tent c) := by
  unfold polarM3
  rw [← reflect_integral (fun x => x^i * tent (-a) x * tent (-b) x * tent (-c) x),
    ← mul_div_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [reflect_tent, neg_neg, neg_pow x, mul_assoc]

theorem reflect_raw (s : Fin 5 → ℝ) :
    polarRaw (tent ∘ (-s)) = polarRaw (tent ∘ s) := by
  simp only [polarRaw, Function.comp_apply, Pi.neg_apply, reflect_m1, reflect_m2, reflect_m3]
  ring

end Polar

theorem polarTent_neg (s : Fin 5 → ℝ) : polarTent (-s) = polarTent s := by
  unfold polarTent polarB
  exact congrArg (· / 120) (Finset.sum_congr rfl fun σ _ => Polar.reflect_raw (s ∘ σ))

theorem polarTent_pos_of_distinct (h : PolarStrict) {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Ioo (-1 : ℝ) 1) (hne : s ≠ t) : 0 < polarTent ![s, s, s, s, t] := by
  rcases lt_or_gt_of_ne hne with hst | hst
  · exact h s t hs.1 hst ht.2
  rw [← polarTent_neg, show -(![s, s, s, s, t] : Fin 5 → ℝ) =
    ![-s, -s, -s, -s, -t] by ext i; fin_cases i <;> rfl]
  exact h (-s) (-t) (neg_le_neg hs.2) (neg_lt_neg hst) (by linarith [ht.1])

/-! ### Moments of the equality cases -/

namespace Polar

/-- Diagonal moments, written as interval integrals for explicit evaluation. -/
def diag (i j : ℕ) (g : ℝ → ℝ) : ℝ :=
  (∫ x in (-1 : ℝ)..1, x ^ i * g x ^ j) / (j : ℝ)

theorem gap_diag (g : ℝ → ℝ) :
    planarGap g = 14 * diag 2 1 g * (diag 2 1 g * diag 0 3 g - diag 1 2 g ^ 2)
      - 5 * diag 0 1 g * (diag 4 1 g * diag 0 3 g - 2 * diag 1 2 g * diag 3 2 g
        + diag 2 1 g * diag 2 3 g) := by
  simp only [planarGap, diag, polarM1, polarM2, polarM3, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), Nat.cast_one, Nat.cast_ofNat,
    div_one, pow_succ, pow_zero, one_mul, ← mul_assoc]

theorem gap_congr {f g : ℝ → ℝ} (h : EqOn f g (Ioo (-1 : ℝ) 1)) :
    planarGap f = planarGap g := by
  have he (i j : ℕ) : diag i j f = diag i j g := by
    unfold diag
    congr 1
    exact intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      (fun x hx => by rw [h hx])
  rw [gap_diag, gap_diag g]
  simp only [he]

/-- The integral of a monomial over a single segment. -/
def monoInt (i : ℕ) (l r : ℝ) : ℝ := (r ^ (i+1) - l ^ (i+1)) / ((i : ℝ)+1)

def affineInt (i j : ℕ) (a b l r : ℝ) : ℝ :=
  ∫ x in l..r, x ^ i * (a + b * x) ^ j

theorem affineInt_one (i : ℕ) (a b l r : ℝ) :
    affineInt i 1 a b l r = a * monoInt i l r + b * monoInt (i+1) l r := by
  have h (x : ℝ) : x ^ i * (a + b * x) ^ 1 = a * x ^ i + b * x ^ (i+1) := by ring
  unfold affineInt monoInt
  simp_rw [h]
  rw [intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, integral_pow]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem affineInt_two (i : ℕ) (a b l r : ℝ) :
    affineInt i 2 a b l r = a^2 * monoInt i l r + 2*a*b * monoInt (i+1) l r +
      b^2 * monoInt (i+2) l r := by
  have h (x : ℝ) : x ^ i * (a + b * x) ^ 2 =
      a^2 * x ^ i + 2*a*b * x ^ (i+1) + b^2 * x ^ (i+2) := by ring
  unfold affineInt monoInt
  simp_rw [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, integral_pow]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem affineInt_three (i : ℕ) (a b l r : ℝ) :
    affineInt i 3 a b l r = a^3 * monoInt i l r + 3*a^2*b * monoInt (i+1) l r +
      3*a*b^2 * monoInt (i+2) l r + b^3 * monoInt (i+3) l r := by
  have h (x : ℝ) : x ^ i * (a + b * x) ^ 3 =
      a^3 * x ^ i + 3*a^2*b * x ^ (i+1) + 3*a*b^2 * x ^ (i+2) + b^3 * x ^ (i+3) := by ring
  unfold affineInt monoInt
  simp_rw [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, integral_pow]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem diag_affine (i j : ℕ) (a b : ℝ) :
    diag i j (fun x => a + b * x) = affineInt i j a b (-1) 1 / (j : ℝ) := rfl

theorem diag_tent (i j : ℕ) (c : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    diag i j (fun x => c * tent s x) =
      (affineInt i j (c/(1+s)) (c/(1+s)) (-1) s +
        affineInt i j (c/(1-s)) (-(c/(1-s))) s 1) / (j : ℝ) := by
  have hc : Continuous (fun x => x ^ i * (c * tent s x) ^ j) :=
    (continuous_id.pow i).mul ((continuous_const.mul (continuous_tent_graph s)).pow j)
  unfold diag affineInt
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1) s) (hc.intervalIntegrable s 1)]
  congr 1
  refine congrArg₂ (· + ·) (intervalIntegral.integral_congr ?_) (intervalIntegral.integral_congr ?_)
  · rw [uIcc_of_le hs.1.le]
    intro x hx
    dsimp only
    rw [tent_left hs.1 hs.2.le hx.2]
    ring
  · rw [uIcc_of_le hs.2.le]
    intro x hx
    dsimp only
    rw [tent_right hs.1.le hs.2 hx.1]
    ring

theorem gap_affine (a b : ℝ) : planarGap (fun x => a + b * x) = 0 := by
  rw [gap_diag]
  simp only [diag_affine, affineInt_one, affineInt_two, affineInt_three, monoInt]
  norm_num
  ring

/-- The seven moments at a single interior knot, allowing arbitrary scale. -/
theorem diag_tent_values (c : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    let g := fun x => c * tent s x
    diag 0 1 g = c ∧
    diag 2 1 g = c * (1+s^2)/6 ∧
    diag 4 1 g = c * (1+s^2+s^4)/15 ∧
    diag 1 2 g = c^2 * s/6 ∧
    diag 3 2 g = c^2 * s * (2*s^2+1)/30 ∧
    diag 0 3 g = c^3/6 ∧
    diag 2 3 g = c^3 * (6*s^2+1)/90 := by
  have hp : 0 < 1+s := by linarith [hs.1]
  have hm : 0 < 1-s := by linarith [hs.2]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [diag_tent _ _ c hs]
    norm_num [affineInt_one, affineInt_two, affineInt_three, monoInt]
    field_simp
    ring

theorem gap_single_tent (c : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    planarGap (fun x => c * tent s x) = 0 := by
  obtain ⟨hD, hE, hF, hG, hH, hI, hJ⟩ := diag_tent_values c hs
  rw [gap_diag, hD, hE, hF, hG, hH, hI, hJ]
  ring

theorem gap_endpoints (a b : ℝ) :
    planarGap (fun x => a * tent (-1) x + b * tent 1 x) = 0 := by
  refine (gap_congr (g := fun x => (a+b)/2 + ((b-a)/2)*x) ?_).trans (gap_affine _ _)
  intro x _
  norm_num [tent]
  ring

end Polar

/-! ### Rigidity on the support of the measure -/

/-- The two possible supports in the equality case. -/
def PolarSupport (ν : Measure ℝ) : Prop :=
  (∃ t ∈ Ioo (-1 : ℝ) 1, ν.support ⊆ {t}) ∨ ν.support ⊆ {(-1 : ℝ), 1}

/-- The shape of g on the open interval. The zero measure is included. -/
def TentOrEndpoints (g : ℝ → ℝ) : Prop :=
  (∃ t ∈ Ioo (-1 : ℝ) 1, ∃ c : ℝ, 0 ≤ c ∧
    ∀ x ∈ Ioo (-1 : ℝ) 1, g x = c * tent t x) ∨
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    ∀ x ∈ Ioo (-1 : ℝ) 1, g x = a * tent (-1) x + b * tent 1 x

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {g : ℝ → ℝ}

/-- Every tuple of support points belongs to the support of the product measure. -/
theorem Polar.mem_joint_support {n : ℕ} {s : Fin n → ℝ} (h : ∀ i, s i ∈ ν.support) :
    s ∈ (joint ν n).support := by
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hU
  rw [nhds_pi] at hU
  obtain ⟨I, _, t, ht, hsub⟩ := Filter.mem_pi.mp hU
  have hle : Set.univ.pi t ⊆ U := fun x hx => hsub fun i _ => hx i (mem_univ i)
  refine lt_of_lt_of_le ?_ (measure_mono hle)
  rw [joint, Measure.pi_pi]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    ((Measure.mem_support_iff_forall _).mp (h i) _ (ht i)).ne')

/-- A zero integral forces the continuous nonnegative polarization to
vanish on *all* tuples of support points, including repeated points or endpoints. -/
theorem polarTent_eq_zero_on_support (h : PolarNonneg)
    (hν : ∀ᵐ s ∂ν, s ∈ Icc (-1 : ℝ) 1)
    (hg : ∀ x ∈ Ioo (-1 : ℝ) 1, g x = ∫ s, tent s x ∂ν) (hzero : planarGap g = 0)
    {s : Fin 5 → ℝ} (hs : ∀ i, s i ∈ ν.support) :
    polarTent s = 0 := by
  rw [planarGap_eq_integral_polarTent hν hg] at hzero
  have hnn : 0 ≤ᵐ[joint ν 5] polarTent :=
    (ae_cube hν 5).mono fun _ ht => polarTent_nonneg h ht
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn
    (integrable_of_continuousOn hν continuousOn_polarTent)).mp hzero
  have hclosed : IsClosed (cube 5 ∩ polarTent ⁻¹' {0}) :=
    continuousOn_polarTent.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hfull : ∀ᵐ t ∂joint ν 5, t ∈ cube 5 ∩ polarTent ⁻¹' {0} :=
    ((ae_cube hν 5).and hae).mono fun _ ht => ⟨ht.1, ht.2⟩
  exact (Measure.support_subset_of_isClosed hclosed hfull (mem_joint_support hs)).2

/-- A second support point gives strict positivity when the singleton knot is
interior. The repeated knot may be an endpoint. -/
theorem planarGap_pos_of_support (h : PolarNonneg) (hstrict : PolarStrict)
    (hν : ∀ᵐ s ∂ν, s ∈ Icc (-1 : ℝ) 1)
    (hg : ∀ x ∈ Ioo (-1 : ℝ) 1, g x = ∫ s, tent s x ∂ν)
    {s t : ℝ} (hs : s ∈ ν.support) (ht : t ∈ ν.support)
    (hi : t ∈ Ioo (-1 : ℝ) 1) (hne : s ≠ t) : 0 < planarGap g := by
  have hc : ν.support ⊆ Icc (-1 : ℝ) 1 := Measure.support_subset_of_isClosed isClosed_Icc hν
  refine (planarGap_nonneg_of_mixture h hν hg).lt_of_ne fun he => ?_
  have hv : ∀ i : Fin 5, (![s, s, s, s, t] : Fin 5 → ℝ) i ∈ ν.support := by
    intro i
    fin_cases i <;> first | exact hs | exact ht
  exact (polarTent_pos_of_distinct hstrict (hc hs) hi hne).ne'
    (polarTent_eq_zero_on_support h hν hg he.symm hv)

theorem polarSupport_of_planarGap_eq_zero (h : PolarNonneg) (hstrict : PolarStrict)
    (hν : ∀ᵐ s ∂ν, s ∈ Icc (-1 : ℝ) 1)
    (hg : ∀ x ∈ Ioo (-1 : ℝ) 1, g x = ∫ s, tent s x ∂ν) (hzero : planarGap g = 0) :
    PolarSupport ν := by
  have hc : ν.support ⊆ Icc (-1 : ℝ) 1 := Measure.support_subset_of_isClosed isClosed_Icc hν
  by_cases hex : ∃ t ∈ Ioo (-1 : ℝ) 1, t ∈ ν.support
  · obtain ⟨t, ht, htν⟩ := hex
    left
    refine ⟨t, ht, ?_⟩
    intro s hs
    change s = t
    by_contra hne
    exact (planarGap_pos_of_support h hstrict hν hg hs htν ht hne).ne' hzero
  right
  intro s hs
  obtain ⟨hl, hu⟩ := hc hs
  rcases hl.eq_or_lt with hs' | hs'
  · exact Or.inl hs'.symm
  rcases hu.eq_or_lt with hs'' | hs''
  · exact Or.inr hs''
  exact (hex ⟨s, ⟨hs', hs''⟩, hs⟩).elim

theorem PolarSupport.tentOrEndpoints (h : PolarSupport ν)
    (hg : ∀ x ∈ Ioo (-1 : ℝ) 1, g x = ∫ s, tent s x ∂ν) : TentOrEndpoints g := by
  have hs : ∀ᵐ s ∂ν, s ∈ ν.support := Measure.support_mem_ae
  rcases h with ⟨t, ht, h⟩ | h
  · left
    refine ⟨t, ht, ν.real univ, measureReal_nonneg, fun x hx => ?_⟩
    rw [hg x hx, ← smul_eq_mul, ← integral_const]
    apply integral_congr_ae
    filter_upwards [hs] with s hs
    rw [show s = t from h hs]
  right
  refine ⟨ν.real {-1}, ν.real {1}, measureReal_nonneg, measureReal_nonneg, fun x hx => ?_⟩
  rw [hg x hx, ← smul_eq_mul, ← smul_eq_mul,
    ← integral_indicator_const _ (measurableSet_singleton (-1 : ℝ)),
    ← integral_indicator_const _ (measurableSet_singleton (1 : ℝ)),
    ← integral_add ((integrable_const _).indicator (measurableSet_singleton _))
      ((integrable_const _).indicator (measurableSet_singleton _))]
  apply integral_congr_ae
  filter_upwards [hs] with s hs
  rcases show s = -1 ∨ s = 1 from h hs with rfl | rfl <;> norm_num [Set.indicator]

theorem tentOrEndpoints_of_planarGap_eq_zero (h : PolarNonneg) (hstrict : PolarStrict)
    (hν : ∀ᵐ s ∂ν, s ∈ Icc (-1 : ℝ) 1)
    (hg : ∀ x ∈ Ioo (-1 : ℝ) 1, g x = ∫ s, tent s x ∂ν) (hzero : planarGap g = 0) :
    TentOrEndpoints g :=
  (polarSupport_of_planarGap_eq_zero h hstrict hν hg hzero).tentOrEndpoints hg

/-- The converse needs neither of the two finite inequalities. -/
theorem TentOrEndpoints.planarGap_eq_zero (h : TentOrEndpoints g) : planarGap g = 0 := by
  rcases h with ⟨s, hs, c, _, he⟩ | ⟨a, b, _, _, he⟩
  · exact (gap_congr he).trans (gap_single_tent c hs)
  · exact (gap_congr he).trans (gap_endpoints a b)

/-- Characterization at the level of the representing measure. -/
theorem planarGap_eq_zero_iff_polarSupport (h : PolarNonneg) (hstrict : PolarStrict)
    (hν : ∀ᵐ s ∂ν, s ∈ Icc (-1 : ℝ) 1)
    (hg : ∀ x ∈ Ioo (-1 : ℝ) 1, g x = ∫ s, tent s x ∂ν) :
    planarGap g = 0 ↔ PolarSupport ν :=
  ⟨polarSupport_of_planarGap_eq_zero h hstrict hν hg,
    fun hs => (hs.tentOrEndpoints hg).planarGap_eq_zero⟩

/-- Appendix A. The gap is nonnegative, and vanishes precisely for a scaled
interior tent or a nonnegative combination of the two endpoint tents on (-1,1). -/
theorem planarGap_of_mixture (h : PolarNonneg) (hstrict : PolarStrict)
    (hν : ∀ᵐ s ∂ν, s ∈ Icc (-1 : ℝ) 1)
    (hg : ∀ x ∈ Ioo (-1 : ℝ) 1, g x = ∫ s, tent s x ∂ν) :
    0 ≤ planarGap g ∧ (planarGap g = 0 ↔ TentOrEndpoints g) :=
  ⟨planarGap_nonneg_of_mixture h hν hg,
    tentOrEndpoints_of_planarGap_eq_zero h hstrict hν hg, TentOrEndpoints.planarGap_eq_zero⟩

/-- Version accepting the closed support inclusion directly. -/
theorem planarGap_of_supported_mixture (h : PolarNonneg) (hstrict : PolarStrict)
    (hν : ν.support ⊆ Icc (-1 : ℝ) 1)
    (hg : ∀ x ∈ Ioo (-1 : ℝ) 1, g x = ∫ s, tent s x ∂ν) :
    0 ≤ planarGap g ∧ (planarGap g = 0 ↔ TentOrEndpoints g) :=
  planarGap_of_mixture h hstrict (mem_of_superset Measure.support_mem_ae hν) hg

end Segments
