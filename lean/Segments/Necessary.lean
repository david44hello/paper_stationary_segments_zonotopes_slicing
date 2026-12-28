-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Traceless
public import Segments.Hermite
public import Segments.InverseCost
public import Segments.Match

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

open Real

namespace Traceless
open Spectral

variable {h : ℕ} {C : Mat h} {M S x L r y u β e : ℝ}

theorem p_bound (hc : C.PosDef) (hx : 0 < x)
    (hm : ((C-1)*(C-1)).trace/x^2 ≤ M) (i : Fin h) :
    p hc i ≤ x * √M := by
  have hall := (div_le_iff₀ (by positivity)).mp hm
  rw [trace_H_sq hc] at hall
  have hs : (p hc i)^2 ≤ M*x^2 :=
    (Finset.single_le_sum (f := fun j => (p hc j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hall
  simpa only [sqrt_mul' _ (sq_nonneg x), sqrt_sq hx.le, mul_comm] using Real.le_sqrt_of_sq_le hs

theorem inverse_cost (hc : C.PosDef) (hr : 0 ≤ r) (hp : ∀ i, p hc i ≤ r) :
    (C-1).trace - log C.det ≤ ((1-C⁻¹)*(1-C⁻¹)).trace*(1+r)*(1/2+r/6) := by
  rw [trace_H hc, log_det_C hc, trace_J_sq hc, ← Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [q_eq hc]
  exact inverse_eigen_cost (neg_one_lt_p hc i) hr (hp i)

theorem Necessary.inverse_test (hn : Necessary C x y u β e L M S)
    (hc : C.PosDef) (hx : 0 < x) :
    Gstar x y u β e ≤ Nzero h x L M * (1+x*√M) * (1/2+x*√M/6) := by
  have hi := inverse_cost hc (by positivity) (p_bound hc hx hn.hM)
  refine (hn.G_le.trans hn.deficit_le).trans ?_
  refine (div_le_div_of_nonneg_right hi (sq_nonneg x)).trans ?_
  rw [mul_div_right_comm, mul_div_right_comm]
  gcongr
  exact hn.hNzero

end Traceless
end Segments
