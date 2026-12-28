-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.ForwardWeighted
public import Segments.Stationarity
public import Segments.GeometryPrism
public import Segments.High

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace Chord.Stats
open Forward

variable {h : ℕ} {Q : Set (Vec h)} {m r : Vec h → ℝ} {b : ℝ}

/-- Width relative to its base average. -/
def R (Q : Set (Vec h)) (r : Vec h → ℝ) (x : Vec h) : ℝ := r x / avg Q r
def u (Q : Set (Vec h)) (r : Vec h → ℝ) : ℝ := (avg Q r)^2/3
def z (Q : Set (Vec h)) (r : Vec h → ℝ) : ℝ := avg Q fun x => (R Q r x-1)^2
def w (Q : Set (Vec h)) (r : Vec h → ℝ) : ℝ := avg Q fun x => (R Q r x-1)^3
def W (Q : Set (Vec h)) (r : Vec h → ℝ) : ℝ := avg Q (fun x => 1/R Q r x) - 1
def s (Q : Set (Vec h)) (m r : Vec h → ℝ) : ℝ := avg Q fun x => R Q r x * m x^2
def t (Q : Set (Vec h)) (r : Vec h → ℝ) : ℝ := 1 - avg Q (fun x => r x^2)/3
def residual (Q : Set (Vec h)) (r : Vec h → ℝ) (δ : ℝ) (x : Vec h) : ℝ :=
  1 + (R Q r x - 1)/δ

theorem mean (hb : 0 < b) (hd : Data Q m r b) : avg Q (R Q r) = 1 := avg_R hb hd

theorem mean_zero (hb : 0 < b) (hd : Data Q m r b) :
    avg Q (fun x => R Q r x - 1) = 0 := by
  have hi : IntegrableOn (R Q r) Q := int_data hd (fun _ _ y => y / avg Q r) (by fun_prop)
  rw [avg_sub hi (integrableOn_const hd.body.compact.measure_lt_top.ne),
    mean hb hd, avg_const hd.body, sub_self]

theorem average_nonneg (hQ : Body Q) {f : Vec h → ℝ} (hn : ∀ x ∈ Q, 0 ≤ f x) : 0 ≤ avg Q f :=
  div_nonneg (setIntegral_nonneg hQ.compact.measurableSet hn) measureReal_nonneg

theorem z_pos (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hnp : ¬ Prism (band Q m r) (vertical h)) : 0 < z Q r := by
  exact lt_of_le_of_ne (average_nonneg hd.body (fun _ _ => sq_nonneg _))
    (fun he => hnp (prism_of_avg_sq_eq_zero hd hb hK.compact he.symm))

theorem volume_eq (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r)) :
    volume.real (band Q m r) = 2 * avg Q r * volume.real Q := by
  rw [volume_band hd.body.compact.measurableSet hK.compact.measurableSet hK.compact.measure_lt_top
    (fun x hx => hb.le.trans (hd.width x hx)), integral_const_mul, avg, mul_assoc,
    div_mul_cancel₀ _ hd.body.vol_pos.ne']

theorem range_lower (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    {δ : ℝ} (hle : volume.real (band Q m (fun x => r x + (0-b))) ≤
      δ * volume.real (band Q m r)) (x : Vec h) (hx : x ∈ Q) : 1-δ ≤ R Q r x := by
  have hfin : volume (band Q m (fun x => r x + (0-b))) < ⊤ := by
    have hi := hd.integrableOn_band_add (0-b) (f := fun _ => (1:ℝ)) continuous_const
    simpa [integrableOn_const_iff] using hi
  have hi : IntegrableOn r Q := int_data hd (fun _ _ y => y) (by fun_prop)
  rw [volume_band (r := fun x => r x + (0-b)) hd.body.compact.measurableSet
    (measurableSet_band hd.body.compact.measurableSet hd.measurable_m
      (hd.measurable_r.add measurable_const)) hfin
      (fun y hy => by linarith [hd.width y hy]), integral_const_mul,
    integral_add hi (integrableOn_const hd.body.compact.measure_lt_top.ne),
    setIntegral_const, smul_eq_mul, volume_eq hd hb hK] at hle
  have hiv : (∫ y in Q, r y) = avg Q r * volume.real Q :=
    (div_mul_cancel₀ _ hd.body.vol_pos.ne').symm
  rw [hiv] at hle
  rw [R, le_div_iff₀ (avg_r_pos hb hd)]
  refine le_trans ?_ (hd.width x hx)
  apply le_of_mul_le_mul_right _ hd.body.vol_pos
  linarith only [hle]

theorem avg_second (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (i j : Fin (h+1)) :
    cov (band Q m r) i j =
      avg Q (fun x => R Q r x * ((Fin.cons (m x) x : Vec (h+1)) i *
        (Fin.cons (m x) x : Vec (h+1)) j +
        (if i = 0 ∧ j = 0 then 1 else 0)*r x^2/3)) := by
  have hi : IntegrableOn (fun x : Vec (h+1) => x i * x j) (band Q m r) :=
    ContinuousOn.integrableOn_compact hK.compact (by fun_prop)
  rw [cov, Matrix.of_apply, avg, integral_band_mul hd.body.compact.measurableSet
    hK.compact.measurableSet (fun x hx => hb.le.trans (hd.width x hx)) i j hi,
    volume_eq hd hb hK]
  conv_rhs => rw [avg]
  simp_rw [R, mul_assoc (2:ℝ), div_mul_eq_mul_div (r _) (avg Q r)]
  rw [integral_const_mul, integral_div]
  ring

theorem horizontal (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hcov : cov (band Q m r) = 1) (i j : Fin h) :
    avg Q (fun x => R Q r x * (x i * x j)) = if i = j then (1:ℝ) else 0 := by
  have hv := avg_second hd hb hK i.succ j.succ
  simpa [hcov, Matrix.one_apply] using hv.symm

theorem avg_norm (hQ : Body Q) : avg Q normSq = (cov Q).trace := by
  simp only [avg, normSq, dotProduct, Matrix.trace, Matrix.diag_apply, cov, Matrix.of_apply]
  rw [integral_finsetSum, Finset.sum_div]
  exact fun i _ => ContinuousOn.integrableOn_compact hQ.compact (by fun_prop)

theorem ell_eq (hd : Data Q m r b)
    (hst : avg Q (fun x => normSq x + m x ^ 2 + r x ^ 2) = (h:ℝ) + 3) :
    (cov Q - 1).trace = 3 * t Q r - avg Q (fun x => m x ^ 2) := by
  have hi : IntegrableOn normSq Q := by
    apply ContinuousOn.integrableOn_compact hd.body.compact
    unfold normSq dotProduct
    fun_prop
  have hi' : IntegrableOn (fun x => normSq x + m x ^ 2) Q :=
    hi.add (int_data hd (fun _ v _ => v^2) (by fun_prop))
  rw [avg_add hi' (int_data hd (fun _ _ y => y^2) (by fun_prop)),
    avg_add hi (int_data hd (fun _ v _ => v^2) (by fun_prop)), avg_norm hd.body] at hst
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, t]
  linarith only [hst]

end Chord.Stats
end Segments
