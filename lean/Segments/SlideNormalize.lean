-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.SlideLists

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set MeasureTheory Filter Topology
namespace Segments
namespace Slide


variable {m : ℕ}

private def horiz (t : ℝ) : Plane →ₗ[ℝ] ℝ where
  toFun z := z 0 + t * z 1
  map_add' z w := by simp only [Pi.add_apply]; ring
  map_smul' r z := by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring

private def vert : Plane →ₗ[ℝ] ℝ := LinearMap.proj 1

/-- Choose a coordinate chart in which every nonzero generator has finite slope. -/
private theorem exists_chart (a : Fin m → Plane) :
    ∃ t, ∀ i, a i ≠ 0 → horiz t (a i) ≠ 0 := by
  obtain ⟨t, ht⟩ := (finite_range fun i => -(a i 0) / (a i 1)).exists_notMem
  refine ⟨t, fun i hi h => ?_⟩
  change a i 0 + t * a i 1 = 0 at h
  by_cases hy : a i 1 = 0
  · apply hi
    rw [hy, mul_zero, add_zero] at h
    ext j
    fin_cases j <;> simp <;> linarith
  exact ht ⟨i, (div_eq_iff hy).mpr (by linarith)⟩

private theorem escapes_slope {a : Fin m → Plane}
    (ha : Submodule.span ℝ (range a) = ⊤) (t c : ℝ) :
    ∃ i, a i ≠ 0 ∧ vert (a i) ≠ c * horiz t (a i) := by
  let F := vert - c • horiz t
  let z : Plane := ![-t,1]
  have hF : F z = 1 := by
    change (1 : ℝ) - c * (-t + t * 1) = 1
    ring
  by_contra! hn
  have hz : z ∈ Submodule.span ℝ (range a) := ha.symm ▸ Submodule.mem_top
  have hs : Submodule.span ℝ (range a) ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    by_cases hi : a i = 0
    · rw [hi,map_zero]
    · exact sub_eq_zero.mpr (hn i hi)
  have h₀ := LinearMap.mem_ker.mp (hs hz)
  linarith

/-- Forms defining the two boundary rays of a cone containing one
orientation of each generator. Both boundary rays are attained. -/
theorem extreme_forms (a : Fin m → Plane) (ha : Submodule.span ℝ (range a) = ⊤) :
    ∃ U V : Plane →ₗ[ℝ] ℝ,
      (∀ z, U z = 0 → V z = 0 → z = 0) ∧
      (∀ i, (0 ≤ U (a i) ∧ 0 ≤ V (a i)) ∨ (U (a i) ≤ 0 ∧ V (a i) ≤ 0)) ∧
      (∃ i, U (a i) ≠ 0 ∧ V (a i) = 0) ∧ (∃ i, V (a i) ≠ 0 ∧ U (a i) = 0) := by
  classical
  obtain ⟨t, ht⟩ := exists_chart a
  let X := horiz t
  let Y := vert
  let s := fun i => Y (a i) / X (a i)
  let I := Finset.univ.filter (fun i => a i ≠ 0)
  have hI (i : Fin m) : i ∈ I ↔ a i ≠ 0 := by simp [I]
  obtain ⟨k,hk,_⟩ := escapes_slope ha t 0
  have hn : I.Nonempty := ⟨k, (hI k).mpr hk⟩
  obtain ⟨l, hl, hlo⟩ := Finset.exists_min_image I s hn
  obtain ⟨r, hr, hhi⟩ := Finset.exists_max_image I s hn
  have he (i : Fin m) (hi : i ∈ I) : Y (a i) = s i * X (a i) :=
    (div_mul_cancel₀ _ (ht i ((hI i).mp hi))).symm
  have hlt : s l < s r := by
    obtain ⟨i,hi,hi'⟩ := escapes_slope ha t (s l)
    have hiI := (hI i).mpr hi
    refine lt_of_lt_of_le (lt_of_le_of_ne (hlo i hiI) ?_) (hhi i hiI)
    intro h
    exact hi' (by change Y (a i) = s l * X (a i); rw [h, ← he i hiI])
  let U := Y - s l • X
  let V := s r • X - Y
  have hu (i : Fin m) (hi : i ∈ I) : U (a i) = (s i - s l) * X (a i) := by
    change Y (a i) - s l * X (a i) = _
    rw [he i hi, sub_mul]
  have hv (i : Fin m) (hi : i ∈ I) : V (a i) = (s r - s i) * X (a i) := by
    change s r * X (a i) - Y (a i) = _
    rw [he i hi, sub_mul]
  refine ⟨U,V,?_,?_,?_,?_⟩
  · intro z hz hz'
    change Y z - s l * X z = 0 at hz
    change s r * X z - Y z = 0 at hz'
    have hX : X z = 0 := (mul_eq_zero.mp (show (s r - s l) * X z = 0 by
      linarith only [hz,hz'])).resolve_left (sub_pos.mpr hlt).ne'
    rw [hX, mul_zero, sub_zero] at hz
    change z 0 + t * z 1 = 0 at hX
    change z 1 = 0 at hz
    rw [hz, mul_zero, add_zero] at hX
    ext j
    fin_cases j
    · exact hX
    · exact hz
  · intro i
    by_cases hi : a i = 0
    · simp [hi]
    have hi' := (hI i).mpr hi
    rw [hu i hi', hv i hi']
    have h₁ := sub_nonneg.mpr (hlo i hi')
    have h₂ := sub_nonneg.mpr (hhi i hi')
    rcases le_total 0 (X (a i)) with h|h
    · exact Or.inl ⟨mul_nonneg h₁ h, mul_nonneg h₂ h⟩
    · exact Or.inr ⟨mul_nonpos_of_nonneg_of_nonpos h₁ h, mul_nonpos_of_nonneg_of_nonpos h₂ h⟩
  · refine ⟨r,?_,?_⟩
    · rw [hu r hr]
      exact mul_ne_zero (sub_pos.mpr hlt).ne' (ht r ((hI r).mp hr))
    · rw [hv r hr, sub_self, zero_mul]
  · refine ⟨l,?_,?_⟩
    · rw [hv l hl]
      exact mul_ne_zero (sub_pos.mpr hlt).ne' (ht l ((hI l).mp hl))
    · rw [hu l hl, sub_self, zero_mul]

private theorem oriented_subset {a b : Fin m → Plane} (h : ∀ i, a i = b i ∨ a i = -b i) :
    zonotope a ⊆ zonotope b := by
  classical
  rintro _ ⟨c,hc,rfl⟩
  let d := fun i => if a i = b i then c i else -(c i)
  refine ⟨d, Zono.mem_cube.mpr ?_, ?_⟩
  · intro i
    have hi := Zono.mem_cube.mp hc i
    dsimp only [d]
    split
    · exact hi
    · exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
  dsimp only
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : a i = b i
  · simp [d,hi]
  · simp only [d, hi, ↓reduceIte, neg_smul]
    rw [(h i).resolve_left hi, smul_neg]

theorem oriented_eq {a b : Fin m → Plane} (h : ∀ i, a i = b i ∨ a i = -b i) :
    zonotope a = zonotope b := by
  refine Subset.antisymm (oriented_subset h) (oriented_subset fun i => ?_)
  rcases h i with he|he
  · exact Or.inl he.symm
  · exact Or.inr (by rw [he,neg_neg])

private theorem weight_pos {p q : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i)
    (h : ∃ i, p i ≠ 0 ∧ q i = 0) : 0 < ∑ i, weight p q i := by
  obtain ⟨i,hi,hq⟩ := h
  apply Finset.sum_pos' (fun j _ => weight_nonneg hp q j)
  refine ⟨i,Finset.mem_univ _,?_⟩
  simpa [weight,hq] using lt_of_le_of_ne (hp i) hi.symm

private theorem weight_div (p q : Fin m → ℝ) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : u = ∑ i, weight p q i) :
    ∑ i, weight (fun j => p j / u) (fun j => q j / v) i = 1 := by
  have he (i : Fin m) :
      weight (fun j => p j / u) (fun j => q j / v) i = weight p q i / u := by
    by_cases hi : q i = 0
    · simp [weight,hi]
    · simp [weight,hi,div_ne_zero hi hv.ne']
  simp_rw [he]
  rw [← Finset.sum_div, ← hw, div_self hu.ne']

private theorem coords {U V : Plane →ₗ[ℝ] ℝ}
    (h : ∀ z, U z = 0 → V z = 0 → z = 0) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∃ A : Plane ≃ₗ[ℝ] Plane, ∀ z, A z = pair (U z / u) (V z / v) := by
  let A : Plane →ₗ[ℝ] Plane :=
    { toFun := fun z => pair (U z / u) (V z / v)
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp [pair] <;> ring
      map_smul' := by
        intro s x
        ext i
        fin_cases i <;> simp [pair] <;> ring }
  have hj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have h₁ : U z / u + V z / v = 0 := congrFun hz 0
    have h₂ : U z / u - V z / v = 0 := congrFun hz 1
    exact h z ((div_eq_zero_iff.mp (by linarith : U z / u = 0)).resolve_right hu.ne')
      ((div_eq_zero_iff.mp (by linarith : V z / v = 0)).resolve_right hv.ne')
  exact ⟨LinearEquiv.ofBijective A ⟨hj, LinearMap.injective_iff_surjective.mp hj⟩, fun _ => rfl⟩

/-- Scale the extreme classes to unit total weight and orient all columns
into the resulting cone. -/
theorem normalize (a : Fin m → Plane) (ha : Submodule.span ℝ (range a) = ⊤) :
    ∃ (A : Plane ≃ₗ[ℝ] Plane) (p q : Fin m → ℝ),
      (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧
      (∑ i, weight p q i = 1) ∧ (∑ i, weight q p i = 1) ∧
      A '' zonotope a = zonotope (fun i => pair (p i) (q i)) := by
  obtain ⟨U,V,h,hs,hu₀,hv₀⟩ := extreme_forms a ha
  let P := fun i => |U (a i)|
  let Q := fun i => |V (a i)|
  let u := ∑ i, weight P Q i
  let v := ∑ i, weight Q P i
  have hp : ∀ i, 0 ≤ P i := fun _ => abs_nonneg _
  have hq : ∀ i, 0 ≤ Q i := fun _ => abs_nonneg _
  have hu : 0 < u := weight_pos hp (by simpa [P,Q] using hu₀)
  have hv : 0 < v := weight_pos hq (by simpa [P,Q] using hv₀)
  obtain ⟨A,hA⟩ := coords h hu hv
  refine ⟨A, fun i => P i / u, fun i => Q i / v,
    fun i => div_nonneg (hp i) hu.le, fun i => div_nonneg (hq i) hv.le,
    weight_div P Q hu hv rfl, weight_div Q P hv hu rfl, ?_⟩
  change A.toLinearMap '' zonotope a = _
  rw [Zono.image]
  apply oriented_eq
  intro i
  change A (a i) = _ ∨ A (a i) = _
  rw [hA]
  rcases hs i with h'|h'
  · left
    simp only [P, Q, abs_of_nonneg h'.1, abs_of_nonneg h'.2]
  right
  simp only [P, Q, abs_of_nonpos h'.1, abs_of_nonpos h'.2]
  ext j
  fin_cases j <;> simp [pair] <;> ring

end Slide
end Segments
