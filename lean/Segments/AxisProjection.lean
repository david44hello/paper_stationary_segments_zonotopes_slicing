-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.AxisGeometry
public import Segments.AxisModel

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false
namespace Axis

/-! Reduction to a one-dimensional marginal for any real linear direction.
The direction is normalized by its second moment on the original base. -/

abbrev Direction := Space →ₗ[ℝ] ℝ

variable {Q : Set Space} {L : Space → ℝ} {M T R k : ℝ} {p : Direction}

theorem first_coordinate (p : Direction) {u : Space} (hu : p u ≠ 0) :
    ∃ A : Space ≃ₗ[ℝ] Space, ∀ x, A x 0 = p x := by
  have hex : ∃ v : Space, v 0 = 1 ∧ p v ≠ 0 := by
    let e : Space := Pi.single 0 1
    have he : e 0 = 1 := by simp [e]
    by_cases hp : p e = 0
    · exact ⟨u + (1-u 0) • e, by simp [he], by simp [map_add,map_smul,hp,hu]⟩
    exact ⟨e,he,hp⟩
  obtain ⟨v,hv,hv'⟩ := hex
  let A : Space →ₗ[ℝ] Space :=
    { toFun := fun x => x + (p x - x 0) • v
      map_add' := by
        intro x y
        simp only [map_add,Pi.add_apply]
        rw [add_sub_add_comm, add_smul]
        abel
      map_smul' := by
        intro c x
        simp only [map_smul,Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [smul_add, smul_smul, mul_sub] }
  have hA (x : Space) : A x 0 = p x := by simp [A,hv]
  have hin : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro x hx
    have hp : p x = 0 := (hA x).symm.trans (by rw [hx];rfl)
    change x + (p x - x 0) • v = 0 at hx
    have hh := congrArg p hx
    simp only [map_add,map_smul,hp,zero_sub,zero_add,map_zero,smul_eq_mul] at hh
    have hx0 := neg_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hv')
    simpa [hp,hx0] using hx
  exact ⟨LinearEquiv.ofInjectiveEndo A hin,hA⟩

structure Normal (Q : Set Space) (p : Direction) (T : ℝ) : Prop where
  pos : 0 < T
  peak : IsGreatest (p '' Q) T
  mean : avg Q (fun x => p x ^ 2) = 1

theorem normal_exists (h : Body Q) (hmean : avg Q (fun x => p x ^ 2) = 1) :
    ∃ T, Normal Q p T := by
  obtain ⟨T,hT⟩ := (h.compact.image p.continuous_of_finiteDimensional).exists_isGreatest
    ((h.full.mono interior_subset).image p)
  refine ⟨T,?_,hT,hmean⟩
  by_contra! hle
  have he (x : Space) (hx : x ∈ Q) : p x = 0 := by
    have h1 := hT.2 (mem_image_of_mem p hx)
    have h2 := hT.2 (mem_image_of_mem p ((h.symm x).mp hx))
    rw [map_neg] at h2
    exact le_antisymm (h1.trans hle) (neg_nonpos.mp (h2.trans hle))
  rw [avg, setIntegral_congr_fun h.compact.measurableSet
    (g := fun _ => (0:ℝ)) (fun x hx => by simp [he x hx])] at hmean
  simp at hmean

structure ProjectionLaw (Q : Set Space) (L : Space → ℝ) (p : Direction)
    (T R : ℝ) (n : ℕ) (f : ℝ → ℝ) : Prop where
  int : IntegrableOn f unitI
  nn : ∀ x ∈ unitI, 0 ≤ f x
  project : ∀ A : ℝ → ℝ, Continuous A →
    avg Q (fun x => L x ^ n * A (p x ^ 2)) = moment f (fun w => A (sq (R^2) w))
  ratio : T = R → ∀ x ∈ unitI, ∀ y ∈ unitI, x ≤ y →
    f x * cone (n+2) y ≤ f y * cone (n+2) x
  anti : T = R → n = 0 → AntitoneOn f unitI
  root : n = 0 → ConcaveOn ℝ (Icc 0 (T/R)) (fun w => Real.sqrt (f w))
  vanish : ∀ w ∈ unitI, T/R < w → f w = 0

theorem Weight.projection (h : Weight Q L M) (hp : Normal Q p T) (hR : T ≤ R) (n : ℕ) :
    ∃ f, ProjectionLaw Q L p T R n f := by
  have hr := hp.pos.trans_le hR
  obtain ⟨u,hu,hu'⟩ := hp.peak.1
  obtain ⟨A,hA⟩ := first_coordinate (R⁻¹ • p) (u := u)
    (by simp [hu', hp.pos.ne',hr.ne'])
  have hcoord (x : Space) : A x 0 = p x / R := by
    rw [hA,LinearMap.smul_apply,smul_eq_mul,div_eq_inv_mul]
  have ht : Peak (A '' Q) (T/R) := by
    refine ⟨⟨A u,⟨u,hu,rfl⟩,by change A u 0 = _; rw [hcoord,hu']⟩,?_⟩
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change A x 0 ≤ _
    rw [hcoord]
    exact div_le_div_of_nonneg_right (hp.peak.2 ⟨x,hx,rfl⟩) hr.le
  have h' := h.image A
  have ht' (he : T = R) : Peak (A '' Q) 1 := by
    rwa [he,div_self hr.ne'] at ht
  refine ⟨_,h'.density_int n,fun w _ => h'.density_nonneg n w,?_,
    fun he => h'.ratio (ht' he) n,?_,?_,?_⟩
  · intro B hB
    rw [← h'.project ht ((div_le_one hr).mpr hR) n
      (show Continuous (fun w => B (sq (R^2) w)) by unfold sq; fun_prop)
      (fun w => by simp [sq]),avg_image]
    have hid (x : Space) : sq (R^2) (A x 0) = p x^2 := by
      rw [sq,hcoord]
      field_simp
    simp_rw [LinearEquiv.symm_apply_apply,hid]
  · rintro he rfl
    exact h'.density_anti (ht' he)
  · rintro rfl
    exact (h'.root ht).subset (Icc_subset_Icc (neg_nonpos.mpr (div_nonneg hp.pos.le hr.le))
      le_rfl) (convex_Icc _ _)
  · intro w _ hw
    rw [density, ht.vanish h'.body (fun h' => hw.not_ge h'.2),mul_zero]

variable {f : ℝ → ℝ}

theorem ProjectionLaw.zero (hf : ProjectionLaw Q L p T R 0 f)
    (A : ℝ → ℝ) (hA : Continuous A) :
    avg Q (fun x => A (p x ^ 2)) = moment f (fun w => A (sq (R^2) w)) := by
  simpa using hf.project A hA

theorem ProjectionLaw.mass_one (hf : ProjectionLaw Q L p T R 0 f) (h : Body Q) :
    (∫ w in unitI, f w) = 1 := by
  simpa [Chord.Forward.avg_const h, moment_const] using
    (hf.zero (fun _ => 1) continuous_const).symm

theorem ProjectionLaw.mean_one (hf : ProjectionLaw Q L p T R 0 f) (hp : Normal Q p T) :
    moment f (sq (R^2)) = 1 :=
  (hf.zero (fun w => w) continuous_id).symm.trans hp.mean

theorem Weight.support (h : Weight Q L M) (hp : Normal Q p T) : T^2 ∈ Icc (3:ℝ) 10 := by
  obtain ⟨f,hf⟩ := h.projection hp le_rfl 0
  have hs := hf.mass_one h.body
  have hq := hf.mean_one hp
  have hcont : Continuous (sq (T^2)) := by unfold sq; fun_prop
  have hm := sq_mono (sq_nonneg T)
  constructor
  · have hh := compare_monotone (pdf_int 0) hf.int hcont (by
      intro x hx y hy hxy
      simpa [pdf,mass] using hf.anti rfl rfl hx hy hxy) hm
    rw [hs,hq,pdf_second,pdf_mass] at hh
    norm_num [mass,second] at hh
    linarith
  have hh := compare_monotone hf.int (pdf_int 1) hcont (by
    intro x hx y hy hxy
    have hl := hf.ratio rfl x hx y hy hxy
    norm_num [pdf,mass,cone] at hl ⊢
    linarith only [hl]) hm
  rw [hs,hq,pdf_second,pdf_mass] at hh
  norm_num [mass,second] at hh
  linarith

theorem Weight.convex_order (h : Weight Q L M) (hp : Normal Q p T)
    (hk : k ∈ unitI) (hV : T^2 ≤ endpoint k)
    {A : ℝ → ℝ} (hA : Continuous A) (hc : ConvexOn ℝ univ A) (hn : ∀ s, 0 ≤ A s) :
    avg Q (fun x => A (p x^2)) ≤ model k A := by
  obtain ⟨f,hf⟩ := h.projection hp (Real.le_sqrt_of_sq_le hV) 0
  have hsq := Real.sq_sqrt (endpoint_pos k).le
  have hq := hf.mean_one hp
  rw [hsq] at hq
  rw [hf.zero A hA,hsq]
  exact crossing hf.int (pdf_int k) ((hf.mass_one h.body).trans (pdf_mass k).symm)
    (hq.trans (pdf_normalized k).symm) (endpoint_pos k)
    (root_crossing hk (mass_pos k) hf.nn (hf.root rfl) hf.vanish) hA hc hn

end Axis
end Segments
