-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.AxisBound
public import Segments.Centered
public import Segments.PrismCovariance
public import Segments.Spectral

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false
namespace Axis

/-! The normalized chord statistic and real linear tests. -/

open Chord Chord.Stats Chord.Forward

variable {Q : Set Space} {m r : Space → ℝ} {b : ℝ}

theorem peak (hd : Data Q m r b) (hb : 0 < b) (x : Space) (hx : x ∈ Q) :
    R Q r x ≤ R Q r 0 := by
  have hmid : (1/2:ℝ) • x + (1/2:ℝ) • (-x) = 0 := by simp
  have h := (Geometry.radius_concave hd).2 hx ((hd.body.symm _).mp hx)
    (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  rw [hmid,hd.even x hx,smul_eq_mul] at h
  exact div_le_div_of_nonneg_right (by linarith) (avg_r_pos hb hd).le

theorem chord_moments (hd : Data Q m r b) (hb : 0 < b)
    (hl : ∀ x ∈ Q, d ≤ R Q r x) :
    Moments Q (fun x => R Q r x - d) (R Q r 0 - d) (z Q r) := by
  constructor
  · refine ⟨hd.body,?_,fun x hx => ⟨sub_nonneg.mpr (hl x hx),
      sub_le_sub_right (peak hd hb x hx) _⟩,?_,(hd.measurable_r.div_const _).sub measurable_const⟩
    · have hr := (Geometry.radius_concave hd).smul (inv_nonneg.mpr (avg_r_pos hb hd).le)
      refine (hr.sub (convexOn_const d hd.body.convex)).congr ?_
      intro x _
      simp only [Pi.sub_apply,smul_eq_mul,R,div_eq_inv_mul]
    intro x hx
    rw [R,R,hd.even x hx]
  · have hi : IntegrableOn (R Q r) Q :=
      int_data hd (fun _ _ y => y/avg Q r) (by fun_prop)
    rw [avg_sub hi (integrableOn_const hd.body.compact.measure_lt_top.ne),
      mean hb hd,avg_const hd.body]
    norm_num [d,D]
  have he : (fun x => (R Q r x-d)^2) = (fun x =>
      D^2 + 2*D*(R Q r x-1) + 1*(R Q r x-1)^2 + 0*(R Q r x-1)^3) := by
    ext x
    unfold d D
    ring
  rw [he,cubic hd hb]
  ring

/-- Lemma 8.1 for any linear direction whose base second moment is one. -/
theorem direction (hd : Data Q m r b) (hb : 0 < b)
    (hl : ∀ x ∈ Q, d ≤ R Q r x) (p : Direction) (hp : avg Q (fun x => p x^2) = 1) :
    D - avg Q (fun x => (R Q r x - d) * p x^2) ≤ r_axis (z Q r) (R Q r 0) :=
  (chord_moments hd hb hl).axis p hp

/-- The identity weighted second moments transfer to any real linear form. -/
theorem weighted_dot (hd : Data Q m r b)
    (hw : ∀ i j : Fin 3, avg Q (fun x => R Q r x * (x i*x j)) = if i = j then 1 else 0)
    (v : Space) : avg Q (fun x => R Q r x * (dotProduct v x)^2) = normSq v := by
  have hs (F : Fin 3 → Space → ℝ) (hF : ∀ i, Continuous (F i)) :
      avg Q (fun x => R Q r x * ∑ i, F i x) = ∑ i, avg Q (fun x => R Q r x * F i x) := by
    have hi (i : Fin 3) : IntegrableOn (fun x => R Q r x * F i x) Q :=
      int_data hd (fun x _ y => y/avg Q r*F i x) (by fun_prop)
    simp only [Finset.mul_sum,avg]
    rw [integral_finsetSum _ (fun i _ => hi i), Finset.sum_div]
  have he (x : Space) : dotProduct v x ^ 2 = ∑ i, ∑ j, (v i*v j)*(x i*x j) := by
    simp only [dotProduct,pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have entry (i j : Fin 3) :
      avg Q (fun x => R Q r x * ((v i*v j)*(x i*x j))) =
        v i*v j*(if i = j then 1 else 0) := by
    simp_rw [mul_left_comm (R Q r _) (v i*v j)]
    rw [avg_mul,hw]
  simp_rw [he]
  rw [hs (fun i x => ∑ j, (v i*v j)*(x i*x j)) (by intros; fun_prop)]
  change _ = ∑ i, v i*v i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs (fun j x => (v i*v j)*(x i*x j)) (by intros; fun_prop)]
  simp [entry]

theorem direction_dot (hd : Data Q m r b) (hb : 0 < b)
    (hl : ∀ x ∈ Q, d ≤ R Q r x)
    (hw : ∀ i j : Fin 3, avg Q (fun x => R Q r x * (x i*x j)) = if i = j then 1 else 0)
    (v : Space) (hv : quad (cov Q) v = 1) :
    1 - normSq v ≤ r_axis (z Q r) (R Q r 0) := by
  rw [quad_cov_eq_avg_sq hd.body.compact] at hv
  have hh := direction hd hb hl (dotProductBilin ℝ ℝ v) hv
  change D - avg Q (fun x => (R Q r x-d) * dotProduct v x^2) ≤ _ at hh
  have hc : Continuous (fun x : Space => dotProduct v x) := continuous_const.dotProduct continuous_id
  have hi : IntegrableOn (fun x => R Q r x * dotProduct v x^2) Q :=
    int_data hd (fun x _ y => y/avg Q r*dotProduct v x^2) (by fun_prop)
  have hj : IntegrableOn (fun x => d * dotProduct v x^2) Q :=
    ContinuousOn.integrableOn_compact hd.body.compact (by fun_prop)
  simp_rw [sub_mul] at hh
  rw [avg_sub hi hj,weighted_dot hd hw,avg_mul,hv] at hh
  unfold D d at hh
  linarith only [hh]

/-- The hypotheses match the dimension-four branch of Chord.ProductAt. -/
theorem eigenvalue (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hi : cov (band Q m r) = 1) (hl : ∀ x ∈ Q, 1 - High.D (3+1) ≤ R Q r x)
    (i : Fin 3) : Spectral.q hd.body.cov_posDef i ≤ r_axis (z Q r) (R Q r 0) := by
  have hc := hd.body.cov_posDef
  let v := Spectral.eigenvector hc i
  let ev := hc.isHermitian.eigenvalues i
  have hpos : 0 < ev := hc.eigenvalues_pos i
  let a := (Real.sqrt ev)⁻¹
  have ha : a^2 = ev⁻¹ := by unfold a; rw [inv_pow,Real.sq_sqrt hpos.le]
  have hv : dotProduct v v = 1 := Spectral.normSq_eigenvector hc i
  have he : (cov Q).mulVec v = ev • v := by
    calc
      _ = (Spectral.fromDiagonal hc hc.isHermitian.eigenvalues).mulVec v :=
        congrArg (fun A => Matrix.mulVec A v) (Spectral.diagonalize_C hc)
      _ = _ := Spectral.fromDiagonal_mulVec hc _ i
  have hn : quad (cov Q) (a • v) = 1 := by
    rw [quad,Matrix.mulVec_smul,he,smul_dotProduct,dotProduct_smul,dotProduct_smul,hv]
    simp only [smul_eq_mul]
    rw [show a*(a*(ev*1)) = a^2*ev by ring,ha,inv_mul_cancel₀ hpos.ne']
  have hw := horizontal hd hb hK hi
  have hl' : ∀ x ∈ Q, d ≤ R Q r x := by norm_num [High.D,d] at hl ⊢; exact hl
  have h := direction_dot hd hb hl' hw _ hn
  have hnorm : normSq (a • v) = ev⁻¹ := by
    rw [normSq,smul_dotProduct,dotProduct_smul,hv,smul_eq_mul,smul_eq_mul,mul_one,← pow_two,ha]
  rw [hnorm] at h
  exact h

end Axis
end Segments
