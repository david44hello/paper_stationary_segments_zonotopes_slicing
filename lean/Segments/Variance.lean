-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Frame

@[expose] public section
noncomputable section

namespace Segments

open Set MeasureTheory

/-!
# Sharp variance in the plane

The main result is `planarVariance_of_mixed_marginal`. The inequality and necessity
of alignment use only the mixed and marginal estimates. The converse also uses the
fourth moment along a diagonal of an isotropic square. The radial case is
`PlanarVariance.radial`.
-/

namespace PlanarVariance

variable {K : Set Plane} {u v : Plane} {N : Mat 2} {b a : ℝ}

private theorem exists_slope (p c q : ℝ) : ∃ t, c * (t * t) + (p - q) * t + -c = 0 := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  apply exists_quadratic_eq_zero hc
  have hd : 0 ≤ discrim c (p - q) (-c) := by
    unfold discrim
    nlinarith [sq_nonneg (p - q), sq_nonneg c]
  exact ⟨_, (Real.mul_self_sqrt hd).symm⟩

/-- An orthonormal eigenbasis, with no sign or ordering restrictions on the eigenvalues. -/
theorem exists_eigenframe (hN : N.IsSymm) :
    ∃ (u v : Plane) (b a : ℝ), Frame u v ∧ N.mulVec u = b • u ∧ N.mulVec v = a • v := by
  obtain ⟨t, ht⟩ := exists_slope (N 0 0) (N 0 1) (N 1 1)
  let s := (Real.sqrt (1 + t ^ 2))⁻¹
  have hp : 0 < 1 + t ^ 2 := by positivity
  have hs : s ^ 2 * (1 + t ^ 2) = 1 := by
    unfold s
    rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  refine ⟨![s, s * t], ![-(s * t), s], N 0 0 + N 0 1 * t, N 1 1 - N 0 1 * t, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp [UnitDir, normSq, dotProduct, Fin.sum_univ_two] <;>
      linarith only [hs]
  · funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hN.apply 0 1]
    · ring
    · linear_combination -s * ht
  · funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hN.apply 0 1]
    · linear_combination -s * ht
    · ring

theorem mulVec_eq (h : Frame u v) (hu : N.mulVec u = b • u) (hv : N.mulVec v = a • v)
    (x : Plane) :
    N.mulVec x = dotProduct u x • (b • u) + dotProduct v x • (a • v) := by
  conv_lhs => rw [expand h x]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hv]

theorem quad_eq (h : Frame u v) (hu : N.mulVec u = b • u) (hv : N.mulVec v = a • v)
    (x : Plane) :
    quad N x = b * dotProduct u x ^ 2 + a * dotProduct v x ^ 2 := by
  rw [quad, mulVec_eq h hu hv, dotProduct_add, dotProduct_comm x, dotProduct_comm x,
    smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct]
  simp only [smul_eq_mul]
  ring

theorem trace_eq (h : Frame u v) (hu : N.mulVec u = b • u) (hv : N.mulVec v = a • v) :
    N.trace = b + a := by
  have hd (i : Fin 2) : N i i = u i * (b * u i) + v i * (a * v i) := by
    have e := congrFun (mulVec_eq h hu hv (Pi.single i 1)) i
    rw [Matrix.mulVec_single_one, dotProduct_single_one, dotProduct_single_one] at e
    exact e
  have hu' := h.1
  have hv' := h.2.1
  simp only [UnitDir, normSq, dotProduct, Fin.sum_univ_two] at hu' hv'
  rw [Matrix.trace_fin_two, hd, hd]
  linear_combination b * hu' + a * hv'

theorem trace_sq_eq (h : Frame u v) (hu : N.mulVec u = b • u) (hv : N.mulVec v = a • v) :
    (N * N).trace = b ^ 2 + a ^ 2 := by
  apply trace_eq h
  · rw [← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul, hu, smul_smul, sq]
  · rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul, sq]

theorem scalar_of_equal (h : Frame u v) (hu : N.mulVec u = a • u)
    (hv : N.mulVec v = a • v) : N = a • (1 : Mat 2) := by
  apply Matrix.mulVec_injective
  funext x
  rw [mulVec_eq h hu hv, Matrix.smul_mulVec, Matrix.one_mulVec,
    smul_comm _ a u, smul_comm _ a v, ← smul_add, ← expand h x]

/-! ## Moments in a frame -/

private theorem avg_add (hK : Body K) {f g : Plane → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg K (fun x => f x + g x) = avg K f + avg K g := by
  have hfi : IntegrableOn f K volume := hf.continuousOn.integrableOn_compact hK.compact
  have hgi : IntegrableOn g K volume := hg.continuousOn.integrableOn_compact hK.compact
  unfold avg
  rw [integral_add hfi hgi, add_div]

private theorem avg_mul (K : Set Plane) (c : ℝ) (f : Plane → ℝ) :
    avg K (fun x => c * f x) = c * avg K f := by
  unfold avg
  rw [integral_const_mul, mul_div_assoc]

/-- The mixed fourth moment of two coordinates. -/
def cross (K : Set Plane) (u v : Plane) : ℝ :=
  avg K (fun x => dotProduct u x ^ 2 * dotProduct v x ^ 2)

theorem cross_comm (K : Set Plane) (u v : Plane) : cross K v u = cross K u v := by
  unfold cross
  simp only [mul_comm (dotProduct v _ ^ 2)]

theorem mixed_eq (hK : Body K) (h : Frame u v) :
    mixed K u = fourth K u + cross K u v := by
  have e : (fun x : Plane => dotProduct u x ^ 2 * normSq x) =
      fun x => dotProduct u x ^ 4 + dotProduct u x ^ 2 * dotProduct v x ^ 2 := by
    funext x
    rw [normSq_eq h]
    ring
  rw [mixed, e, avg_add hK] <;> first | rfl | fun_prop

theorem variance_eq (hK : Body K) (hcov : cov K = 1) (h : Frame u v)
    (hu : N.mulVec u = b • u) (hv : N.mulVec v = a • v) :
    variance K (quad N) = b ^ 2 * (fourth K u - 1) + a ^ 2 * (fourth K v - 1) +
      2 * b * a * (cross K u v - 1) := by
  have hmean : avg K (quad N) = b + a := by
    rw [show quad N = _ from funext (quad_eq h hu hv), avg_add hK, avg_mul K b, avg_mul K a,
      second_eq_one hK hcov h.1, second_eq_one hK hcov h.2.1, mul_one, mul_one] <;> fun_prop
  have e : (fun x : Plane => quad N x ^ 2) =
      fun x => b ^ 2 * dotProduct u x ^ 4 + a ^ 2 * dotProduct v x ^ 4 +
        (2 * b * a) * (dotProduct u x ^ 2 * dotProduct v x ^ 2) := by
    funext x
    rw [quad_eq h hu hv]
    ring
  rw [variance, hmean, e, avg_add hK, avg_add hK, avg_mul K (b ^ 2), avg_mul K (a ^ 2),
    avg_mul K (2 * b * a)] <;> try fun_prop
  unfold fourth cross
  ring

/-- Variance of a scalar quadratic form in terms of the two mixed moments. -/
theorem variance_scalar (hK : Body K) (hcov : cov K = 1) (h : Frame u v)
    (hu : N.mulVec u = a • u) (hv : N.mulVec v = a • v) :
    variance K (quad N) = a ^ 2 * (mixed K u + mixed K v - 4) := by
  rw [variance_eq hK hcov h hu hv, mixed_eq hK h, mixed_eq hK (swap h), cross_comm K u v]
  ring

theorem radial_eq (hK : Body K) (hcov : cov K = 1) (h : Frame u v) :
    variance K normSq = mixed K u + mixed K v - 4 := by
  have h1 (x : Plane) : (1 : Mat 2).mulVec x = (1 : ℝ) • x := by simp
  have hq : quad (1 : Mat 2) = normSq := by
    funext x
    rw [quad, Matrix.one_mulVec, normSq]
  simpa only [hq, one_pow, one_mul] using variance_scalar hK hcov h (h1 u) (h1 v)

/-- The radial corollary, including the equality characterization, uses only the mixed bound. -/
theorem radial (hm : PlanarMixed) (K : Set Plane) (hK : Body K) (hcov : cov K = 1) :
    variance K normSq ≤ 8 / 5 ∧ (variance K normSq = 8 / 5 ↔ Square K) := by
  have h : Frame ![1, 0] ![0, 1] := by
    simp [Frame, UnitDir, normSq, dotProduct, Fin.sum_univ_two]
  obtain ⟨hu, hu'⟩ := hm K hK hcov _ h.1
  obtain ⟨hv, hv'⟩ := hm K hK hcov _ h.2.1
  rw [radial_eq hK hcov h]
  refine ⟨by linarith, fun heq => hu'.mp (by linarith), fun hs => ?_⟩
  rw [hu'.mpr hs, hv'.mpr hs]
  norm_num

/-! ## Rotated coordinates and marginal estimates -/

theorem support_max (hK : Body K) (u : Plane) :
    ∃ T : ℝ, IsGreatest (dotProduct u '' K) T := by
  have hc : Continuous (dotProduct u) := continuous_const.dotProduct continuous_id
  exact (hK.compact.image hc).exists_isGreatest ((hK.full.mono interior_subset).image _)

theorem marginal_bounds (hg : Marginal) (hK : Body K) (hcov : cov K = 1) (hu : UnitDir u) :
    9 / 5 ≤ fourth K u ∧ fourth K u ≤ 12 / 5 ∧
    (fourth K u = 12 / 5 → ∃ (v : Plane) (r : ℝ), Frame u v ∧ 0 < r ∧ K = Diamond u v r) := by
  obtain ⟨T, hT⟩ := support_max hK u
  obtain ⟨_, _, hl, hr, he⟩ := hg K hK hcov u hu T hT
  exact ⟨hl, by linarith [sq_nonneg (6 - T ^ 2)], he⟩

private theorem rotated_units (h : Frame u v) {s : ℝ} (hs : s ^ 2 = 1 / 2) :
    UnitDir (s • (u + v)) ∧ UnitDir (s • (u - v)) := by
  have hu : dotProduct u u = 1 := h.1
  have hv : dotProduct v v = 1 := h.2.1
  simp only [UnitDir, normSq, smul_dotProduct, dotProduct_smul, add_dotProduct,
    dotProduct_add, sub_dotProduct, dotProduct_sub, smul_eq_mul, hu, hv, h.2.2, (swap h).2.2]
  constructor <;> linarith only [hs]

private theorem rotated_fourth (hK : Body K) (u v : Plane) {s : ℝ} (hs : s ^ 2 = 1 / 2) :
    fourth K (s • (u + v)) + fourth K (s • (u - v)) =
      (1 / 2) * (fourth K u + fourth K v + 6 * cross K u v) := by
  have hs4 : s ^ 4 = 1 / 4 := by
    rw [show 4 = 2 * 2 by norm_num, pow_mul, hs]
    norm_num
  have e : (fun x : Plane =>
      dotProduct (s • (u + v)) x ^ 4 + dotProduct (s • (u - v)) x ^ 4) =
      fun x => (1 / 2 : ℝ) * (dotProduct u x ^ 4 + dotProduct v x ^ 4 +
        6 * (dotProduct u x ^ 2 * dotProduct v x ^ 2)) := by
    funext x
    rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, add_dotProduct,
      sub_dotProduct, mul_pow, mul_pow, hs4]
    ring
  unfold fourth cross
  rw [← avg_add hK, e, avg_mul K (1 / 2), avg_add hK, avg_add hK, avg_mul K 6] <;> fun_prop

/-- Applying the lower fourth moment bound in two directions at 45 degrees. -/
theorem cross_lower (hg : Marginal) (hK : Body K) (hcov : cov K = 1) (h : Frame u v) :
    36 / 5 ≤ fourth K u + fourth K v + 6 * cross K u v := by
  have hs : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  obtain ⟨hp, hn⟩ := rotated_units h hs
  linarith only [(marginal_bounds hg hK hcov hp).1, (marginal_bounds hg hK hcov hn).1,
    rotated_fourth hK u v hs]

/-- Lower bound on the cross moment with both marginal support deficits. -/
theorem cross_lower_deficit (hg : Marginal) (hK : Body K) (hcov : cov K = 1)
    (h : Frame u v) {T U : ℝ}
    (hT : IsGreatest (dotProduct u '' K) T) (hU : IsGreatest (dotProduct v '' K) U) :
    2 / 5 + ((6 - T ^ 2) ^ 2 / 15 + (6 - U ^ 2) ^ 2 / 15) / 6 ≤ cross K u v := by
  linarith only [cross_lower hg hK hcov h, (hg K hK hcov u h.1 T hT).2.2.2.1,
    (hg K hK hcov v h.2.1 U hU).2.2.2.1]

/-! ## Variance deficits

Retain the actual fourth moment gaps first. The support estimates follow by replacing
each gap by its lower bound from the marginal theorem.
-/

/-- The coefficient hypothesis covers both signs when the second eigenvalue lies
between zero and the first eigenvalue. -/
theorem same_sign_gap (hm : PlanarMixed) (hK : Body K) (hcov : cov K = 1)
    (h : Frame u v) (hu : N.mulVec u = b • u) (hv : N.mulVec v = a • v)
    (ha : 0 ≤ a * (b - a)) :
    variance K (quad N) ≤ 2 * (N * N).trace - 3 / 5 * N.trace ^ 2 -
      (b - a) ^ 2 * (12 / 5 - fourth K u) := by
  have hx := (hm K hK hcov u h.1).1
  have hy := (hm K hK hcov v h.2.1).1
  rw [mixed_eq hK h] at hx
  rw [mixed_eq hK (swap h), cross_comm K u v] at hy
  rw [variance_eq hK hcov h hu hv, trace_eq h hu hv, trace_sq_eq h hu hv]
  linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hx (sq_nonneg a),
    mul_le_mul_of_nonneg_left hy (sq_nonneg a)]

/-- The rotated estimate controls the mixed term when the eigenvalues have opposite signs. -/
theorem opposite_sign_gap (hg : Marginal) (hK : Body K) (hcov : cov K = 1)
    (h : Frame u v) (hu : N.mulVec u = b • u) (hv : N.mulVec v = a • v)
    (hba : b * a ≤ 0) :
    variance K (quad N) ≤ 2 * (N * N).trace - 3 / 5 * N.trace ^ 2 -
      (b ^ 2 - b * a / 3) * (12 / 5 - fourth K u) -
      (a ^ 2 - b * a / 3) * (12 / 5 - fourth K v) := by
  rw [variance_eq hK hcov h hu hv, trace_eq h hu hv, trace_sq_eq h hu hv]
  linarith only [mul_le_mul_of_nonpos_left (cross_lower hg hK hcov h) hba]

/-- The retained support deficit in the paper, equation (planar-deficit). -/
theorem same_sign_deficit (hm : PlanarMixed) (hg : Marginal) (hK : Body K) (hcov : cov K = 1)
    (h : Frame u v) (hu : N.mulVec u = b • u) (hv : N.mulVec v = a • v)
    (ha : 0 ≤ a * (b - a)) {T : ℝ} (hT : IsGreatest (dotProduct u '' K) T) :
    variance K (quad N) ≤ 7 / 5 * (b ^ 2 + a ^ 2) - 6 / 5 * a * b -
      (b - a) ^ 2 * ((6 - T ^ 2) ^ 2 / 15) := by
  have hb := same_sign_gap hm hK hcov h hu hv ha
  rw [trace_eq h hu hv, trace_sq_eq h hu hv] at hb
  have hx := (hg K hK hcov u h.1 T hT).2.2.2.1
  linarith only [hb, mul_le_mul_of_nonneg_left hx (sq_nonneg (b - a))]

/-- The support deficit with opposite signs, including both coordinates. -/
theorem opposite_sign_deficit (hg : Marginal) (hK : Body K) (hcov : cov K = 1)
    (h : Frame u v) (hu : N.mulVec u = b • u) (hv : N.mulVec v = a • v)
    (hba : b * a ≤ 0) {T U : ℝ}
    (hT : IsGreatest (dotProduct u '' K) T) (hU : IsGreatest (dotProduct v '' K) U) :
    variance K (quad N) ≤ 7 / 5 * (b ^ 2 + a ^ 2) - 6 / 5 * a * b -
      (b ^ 2 - b * a / 3) * ((6 - T ^ 2) ^ 2 / 15) -
      (a ^ 2 - b * a / 3) * ((6 - U ^ 2) ^ 2 / 15) := by
  have hb := opposite_sign_gap hg hK hcov h hu hv hba
  rw [trace_eq h hu hv, trace_sq_eq h hu hv] at hb
  have hx := (hg K hK hcov u h.1 T hT).2.2.2.1
  have hy := (hg K hK hcov v h.2.1 U hU).2.2.2.1
  have hw (t : ℝ) : 0 ≤ t ^ 2 - b * a / 3 := by linarith [sq_nonneg t]
  linarith only [hb, mul_le_mul_of_nonneg_left hx (hw b), mul_le_mul_of_nonneg_left hy (hw a)]

/-! ## Equality in an eigenbasis -/

/-- Order the eigenvalues by absolute value. If they are distinct, equality forces the
first coordinate to attain the upper fourth moment, including when the absolute values tie. -/
theorem ordered_bound (hm : PlanarMixed) (hg : Marginal) (hK : Body K) (hcov : cov K = 1)
    (h : Frame u v) (hu : N.mulVec u = b • u) (hv : N.mulVec v = a • v)
    (hab : a ^ 2 ≤ b ^ 2) :
    variance K (quad N) ≤ 2 * (N * N).trace - 3 / 5 * N.trace ^ 2 ∧
    (variance K (quad N) = 2 * (N * N).trace - 3 / 5 * N.trace ^ 2 →
      b = a ∨ fourth K u = 12 / 5) := by
  have hx := (marginal_bounds hg hK hcov h.1).2.1
  have gap : ∃ d : ℝ, 0 ≤ d ∧ (b ≠ a → 0 < d) ∧
      variance K (quad N) ≤ 2 * (N * N).trace - 3 / 5 * N.trace ^ 2 -
        d * (12 / 5 - fourth K u) := by
    rcases lt_or_ge (b * a) 0 with hba | hba
    · have hw (t : ℝ) : 0 < t ^ 2 - b * a / 3 := by linarith only [sq_nonneg t, hba]
      refine ⟨_, (hw b).le, fun _ => hw b, ?_⟩
      have hy := (marginal_bounds hg hK hcov h.2.1).2.1
      exact (opposite_sign_gap hg hK hcov h hu hv hba.le).trans
        (sub_le_self _ (mul_nonneg (hw a).le (sub_nonneg.mpr hy)))
    · have hs : (a ^ 2) ^ 2 ≤ (b * a) ^ 2 := by
        rw [mul_pow, sq (a ^ 2)]
        exact mul_le_mul_of_nonneg_right hab (sq_nonneg a)
      have ha : 0 ≤ a * (b - a) := by linarith only [le_of_sq_le_sq hs hba]
      exact ⟨_, sq_nonneg (b - a), fun hne => sq_pos_of_ne_zero (sub_ne_zero.mpr hne),
        same_sign_gap hm hK hcov h hu hv ha⟩
  obtain ⟨d, hd, hd', he⟩ := gap
  refine ⟨he.trans (sub_le_self _ (mul_nonneg hd (sub_nonneg.mpr hx))), fun heq => ?_⟩
  by_cases hba : b = a
  · exact Or.inl hba
  right
  by_contra hne
  linarith only [heq, he, mul_pos (hd' hba) (sub_pos.mpr (hx.lt_of_ne hne))]

/-- Marginal rigidity selects one diagonal. Its perpendicular is automatically
an eigenvector, even if it has the opposite orientation to the original one. -/
theorem aligned_of_fourth (hg : Marginal) (hK : Body K) (hcov : cov K = 1)
    (h : Frame u v) (hu : N.mulVec u = b • u) (hv : N.mulVec v = a • v)
    (he : fourth K u = 12 / 5) : Aligned K N := by
  obtain ⟨w, r, hw, hr, hD⟩ := (marginal_bounds hg hK hcov h.1).2.2 he
  refine ⟨u, w, r, b, a, hw, hr, hD, hu, ?_⟩
  have ew := expand h w
  rw [hw.2.2, zero_smul, zero_add] at ew
  rw [mulVec_eq h hu hv, hw.2.2, zero_smul, zero_add, smul_comm _ a v, ← ew]

/-- In the repeated eigenvalue case every diagonal of the square is an eigenvector. -/
theorem aligned_of_scalar_eq (hm : PlanarMixed) (hK : Body K) (hcov : cov K = 1)
    (h : Frame u v) (hu : N.mulVec u = a • u) (hv : N.mulVec v = a • v) (hne : N ≠ 0)
    (he : variance K (quad N) = 2 * (N * N).trace - 3 / 5 * N.trace ^ 2) :
    Aligned K N := by
  have hN := scalar_of_equal h hu hv
  have ha : a ≠ 0 := by
    intro ha
    exact hne (by rw [hN, ha, zero_smul])
  have hr : variance K normSq = 8 / 5 := by
    rw [variance_scalar hK hcov h hu hv, trace_eq h hu hv, trace_sq_eq h hu hv] at he
    rw [radial_eq hK hcov h]
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    linarith only [he]
  obtain ⟨w, z, r, hwz, hr', hD⟩ := (radial hm K hK hcov).2.mp hr
  refine ⟨w, z, r, a, a, hwz, hr', hD, ?_, ?_⟩ <;>
    rw [hN, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The inequality and its rigidity for any orthonormal eigenframe. -/
theorem bound_in_frame (hm : PlanarMixed) (hg : Marginal) (hK : Body K) (hcov : cov K = 1)
    (h : Frame u v) (hu : N.mulVec u = b • u) (hv : N.mulVec v = a • v) :
    variance K (quad N) ≤ 2 * (N * N).trace - 3 / 5 * N.trace ^ 2 ∧
    (N ≠ 0 → variance K (quad N) = 2 * (N * N).trace - 3 / 5 * N.trace ^ 2 → Aligned K N) := by
  rcases le_total (a ^ 2) (b ^ 2) with hab | hba
  · obtain ⟨hle, he⟩ := ordered_bound hm hg hK hcov h hu hv hab
    refine ⟨hle, fun hne heq => ?_⟩
    rcases he heq with rfl | hx
    · exact aligned_of_scalar_eq hm hK hcov h hu hv hne heq
    · exact aligned_of_fourth hg hK hcov h hu hv hx
  · obtain ⟨hle, he⟩ := ordered_bound hm hg hK hcov (swap h) hv hu hba
    refine ⟨hle, fun hne heq => ?_⟩
    rcases he heq with rfl | hy
    · exact aligned_of_scalar_eq hm hK hcov h hu hv hne heq
    · exact aligned_of_fourth hg hK hcov (swap h) hv hu hy

/-- On a square the supplied diagonal moment and the mixed equality determine
the remaining fourth moment in the diagonal frame. -/
theorem equality_of_aligned (hm : PlanarMixed)
    (hd : ∀ K : Set Plane, Body K → cov K = 1 → ∀ (u v : Plane) (r : ℝ),
      Frame u v → 0 < r → K = Diamond u v r → fourth K u = 12 / 5)
    (hK : Body K) (hcov : cov K = 1) (hA : Aligned K N) :
    variance K (quad N) = 2 * (N * N).trace - 3 / 5 * N.trace ^ 2 := by
  obtain ⟨u, v, r, b, a, h, hr, hD, hu, hv⟩ := hA
  have hD' : K = Diamond v u r := by
    rw [hD]
    ext x
    simp only [Diamond, mem_ofPred_eq, add_comm]
  have hx := hd K hK hcov u v r h hr hD
  have hy := hd K hK hcov v u r (swap h) hr hD'
  have hm' := (hm K hK hcov u h.1).2.mpr ⟨u, v, r, h, hr, hD⟩
  rw [mixed_eq hK h] at hm'
  have hc : cross K u v = 2 / 5 := by linarith only [hx, hm']
  rw [variance_eq hK hcov h hu hv, trace_eq h hu hv, trace_sq_eq h hu hv, hx, hy, hc]
  ring

end PlanarVariance

/-- Sharp planar variance and equality for arbitrary symmetric matrices. -/
theorem planarVariance_of_mixed_marginal (hm : PlanarMixed) (hg : Marginal)
    (hd : ∀ K : Set Plane, Body K → cov K = 1 → ∀ (u v : Plane) (r : ℝ),
      Frame u v → 0 < r → K = Diamond u v r → fourth K u = 12 / 5) :
    PlanarVariance := by
  intro K hK hcov N hN
  obtain ⟨u, v, b, a, h, hu, hv⟩ := PlanarVariance.exists_eigenframe hN
  obtain ⟨hle, he⟩ := PlanarVariance.bound_in_frame hm hg hK hcov h hu hv
  exact ⟨hle, fun hne => ⟨he hne, PlanarVariance.equality_of_aligned hm hd hK hcov⟩⟩

end Segments
