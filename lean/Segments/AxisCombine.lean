-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.AxisProjection

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false
namespace Axis

open Chord.Forward

/-! From the two lifts to one affine bound for every support bracket. -/

def D : ℝ := 3/5
def d : ℝ := 2/5
def slope (b ν t : ℝ) := ν*(1-t)/(2*b)
def G (b q ν t C z : ℝ) := D*(1-ν*q) + ν*b/2*C + slope b ν t*(D^2+z)
def test (Q : Set Space) (L : Space → ℝ) (p : Direction) :=
  D - avg Q (fun x => L x * (p x)^2)

structure Moments (Q : Set Space) (L : Space → ℝ) (M z : ℝ)  : Prop extends Weight Q L M where
  mean : avg Q L = D
  sq : avg Q (fun x => L x ^ 2) = D^2+z

variable {Q : Set Space} {L : Space → ℝ} {M z T v k b a q e ν t τ β C : ℝ}
  {p : Direction}

theorem Weight.int (h : Weight Q L M) (p : Direction) (F : ℝ → ℝ → ℝ)
    (hc : Continuous (fun x : ℝ × ℝ => F x.1 x.2)) :
    IntegrableOn (fun x => F (L x) (p x^2)) Q := by
  have hp : Continuous (fun x => p x ^ 2) := p.continuous_of_finiteDimensional.pow _
  have hK := isCompact_Icc (a := (0:ℝ)) (b := M) |>.prod (h.body.compact.image hp)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  apply IntegrableOn.of_bound h.body.compact.measure_lt_top
    (hc.measurable.comp (h.meas.prodMk hp.measurable)).aestronglyMeasurable B
  filter_upwards [ae_restrict_mem h.body.compact.measurableSet] with x hx
  exact hB (L x,p x^2) ⟨h.mem x hx,mem_image_of_mem _ hx⟩

theorem Moments.first (h : Moments Q L M z) (hp : Normal Q p T)
    (hv : 0 < v) (hvT : v ≤ T^2) (hq : 0 < q) (hν : ν ≤ nu v q) :
    ν * avg Q (fun x => L x * min (p x^2) q) ≤ avg Q (fun x => L x * p x^2) := by
  obtain ⟨f,hf⟩ := h.toWeight.projection hp le_rfl 1
  have h1 := hf.project (fun s => min s q) (by fun_prop)
  have h2 := hf.project (fun s => s) continuous_id
  simp only [pow_one] at h1 h2
  refine le_trans (mul_le_mul_of_nonneg_right hν
    (Chord.Stats.average_nonneg h.body (fun x hx =>
      mul_nonneg (h.mem x hx).1 (le_min (sq_nonneg _) hq.le)))) ?_
  rw [h1,h2]
  exact first_law hf.int hf.nn (hf.ratio rfl) hv hvT hq

theorem Moments.second (h : Moments Q L M z) (hp : Normal Q p T)
    (hv : 0 < v) (hvT : v ≤ T^2) (ha : a < q) (ht : t ≤ tail v a q) :
    t * (D^2+z) ≤ avg Q (fun x => L x^2 * delta a q (p x^2)) := by
  obtain ⟨f,hf⟩ := h.toWeight.projection hp le_rfl 2
  have h1 := hf.project (fun _ => 1) continuous_const
  simp only [moment_const,mul_one,h.sq] at h1
  have h2 := hf.project (delta a q) (by unfold delta call; fun_prop)
  have hn : 0 ≤ D^2+z := h.sq ▸ Chord.Stats.average_nonneg h.body (fun _ _ => sq_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_right ht hn)
  rw [h1,h2]
  exact second_law hf.int hf.nn (hf.ratio rfl) hv hvT ha

theorem Moments.put_mean (h : Moments Q L M z) (p : Direction) (q : ℝ) :
    avg Q (fun x => L x * put q (p x^2)) =
      q*D - avg Q (fun x => L x * min (p x^2) q) := by
  have he (x : Space) : L x * put q (p x^2) = q * L x - L x * min (p x^2) q := by
    unfold put
    rcases le_total (p x^2) q with hx | hx
    · rw [min_eq_left hx,max_eq_left (sub_nonneg.mpr hx)]; ring
    rw [min_eq_right hx,max_eq_right (sub_nonpos.mpr hx)]; ring
  simp_rw [he]
  rw [avg_sub (h.toWeight.int p (fun l _ => q*l) (by fun_prop))
    (h.toWeight.int p (fun l s => l*min s q) (by fun_prop)),avg_mul,h.mean]

theorem Moments.fit (h : Moments Q L M z) (hp : Normal Q p T)
    (hk : k ∈ unitI) (hT : T^2 ≤ endpoint k) (hb : 0 < b) (ha : a < q)
    (he : e ≤ a) (hτ : 0 ≤ τ) (hC : cost k a q e τ ≤ C) :
    2*b * avg Q (fun x => L x * put q (p x^2)) -
        ((D^2+z) - avg Q (fun x => L x^2 * delta a q (p x^2))) ≤
      2*b*M*τ*I₁ k e + b^2*C := by
  have hM : 0 ≤ M := by
    obtain ⟨x,hx⟩ := h.body.full.mono interior_subset
    exact (h.mem x hx).1.trans (h.mem x hx).2
  have hψ := continuous_psi M b a q
  have hi := h.toWeight.int p (fun l s => l*put q s) (by unfold put; fun_prop)
  have hi2 := h.toWeight.int p (fun l _ => l^2) (by fun_prop)
  have hi3 := h.toWeight.int p (fun l s => l^2*delta a q s) (by unfold delta call; fun_prop)
  have hi4 := h.toWeight.int p (fun _ s => psi M b a q s) (hψ.comp continuous_snd)
  have hc := h.toWeight.convex_order hp hk hT hψ (convex_psi hM b a q)
    (fun _ => le_max_of_le_left (phi_nonneg hM _))
  apply le_trans _ (hc.trans ((model_mono k hψ (by unfold majorant put; fun_prop)
    (upper_psi hM hb ha he hτ)).trans ?_))
  · rw [← h.sq, ← avg_mul, ← avg_sub hi2 hi3]
    have hu := h.toWeight.int p (fun l s => 2*b*(l*put q s)) (by unfold put; fun_prop)
    have hv := h.toWeight.int p (fun l s => l^2-l^2*delta a q s)
      (by unfold delta call; fun_prop)
    rw [← avg_sub hu hv]
    apply avg_mono h.body (hu.sub hv) hi4
    intro x hx
    simp only [Pi.sub_apply]
    linarith only [lower_psi ha (h.mem x hx) b (p x^2)]
  rw [model_majorant]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hC (sq_nonneg _))

theorem combine {X Y H I : ℝ} (hb : 0 < b) (hn : 0 ≤ ν)
    (h1 : ν*Y ≤ X) (h2 : t*(D^2+z) ≤ H)
    (hfit : 2*b*(q*D-Y)-((D^2+z)-H) ≤ 2*b*M*τ*I + b^2*C)
    (hτ : ν*τ*I = β) :
    D-X ≤ β*M + G b q ν t C z := by
  unfold G slope
  apply le_of_mul_le_mul_left _ (show 0 < 2*b by positivity)
  rw [show 2*b*(β*M+(D*(1-ν*q)+ν*b/2*C + ν*(1-t)/(2*b)*(D^2+z))) =
      2*b*(β*M+D*(1-ν*q)+ν*b/2*C) + ν*(1-t)*(D^2+z) by field_simp; ring]
  linarith only [mul_le_mul_of_nonneg_left hfit hn, mul_le_mul_of_nonneg_left h1 hb.le,
    mul_le_mul_of_nonneg_left h2 hn, congrArg (fun x => 2*b*M*x) hτ]

/-- One bracket of (axisG). The remaining scalar data can be chosen exactly
or rounded outwards independently for each bracket. -/
theorem Moments.bracket (h : Moments Q L M z) (hp : Normal Q p T)
    (hv : 0 < v) (hvT : v ≤ T^2) (hk : k ∈ unitI) (hT : T^2 ≤ endpoint k)
    (hb : 0 < b) (hq : 0 < q) (ha : a < q) (he : e ≤ a)
    (hn : 0 ≤ ν) (hν : ν ≤ nu v q) (ht : t ≤ tail v a q)
    (hτ : 0 ≤ τ) (hβ : ν*τ*I₁ k e = β) (hC : cost k a q e τ ≤ C) :
    test Q L p ≤ β*M + G b q ν t C z := by
  have hfit := h.fit hp hk hT hb ha he hτ hC
  rw [h.put_mean] at hfit
  exact combine hb hn (h.first hp hv hvT hq hν) (h.second hp hv hvT ha ht) hfit hβ

end Axis
end Segments
