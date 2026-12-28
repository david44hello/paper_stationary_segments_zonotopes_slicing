-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace TentPoly

open MvPolynomial

abbrev Poly := MvPolynomial (Fin 6) ℤ

/-- A coefficientwise majorant with bounded value at the all-ones tuple.
The majorant need never be expanded. -/
def Mass (p : Poly) (b : ℤ) : Prop :=
  ∃ q : Poly, (∀ m, |p.coeff m| ≤ q.coeff m) ∧ eval (fun _ => 1) q ≤ b

namespace Mass

variable {p r : Poly} {a b : ℤ}

theorem coeff_le (h : Mass p a) (m : Fin 6 →₀ ℕ) : |p.coeff m| ≤ a := by
  obtain ⟨q, hq, hqa⟩ := h
  have hpos (n) : 0 ≤ q.coeff n := (abs_nonneg _).trans (hq n)
  refine (hq m).trans (le_trans ?_ hqa)
  rw [eval_eq']
  simp only [one_pow, Finset.prod_const_one, mul_one]
  by_cases hm : m ∈ q.support
  · exact Finset.single_le_sum (fun i _ => hpos i) hm
  · rw [notMem_support_iff.mp hm]
    exact Finset.sum_nonneg fun n _ => hpos n

theorem nonneg (h : Mass p a) : 0 ≤ a := (abs_nonneg _).trans (h.coeff_le 0)

theorem weaken (h : Mass p a) (hab : a ≤ b) : Mass p b := by
  obtain ⟨q,hq,hqa⟩ := h
  exact ⟨q, hq, hqa.trans hab⟩

theorem var (i : Fin 6) : Mass (X i) 1 := by
  refine ⟨X i, fun m => ?_, by simp⟩
  rw [coeff_X]
  split <;> simp

theorem constant (b : ℤ) (hb : 0 ≤ b) : Mass (C b) b := by
  refine ⟨C b, fun m => ?_, by simp⟩
  rw [coeff_C]
  split <;> simp [abs_of_nonneg hb]

theorem nat (n : ℕ) : Mass (n : Poly) (n : ℤ) := by
  simpa using constant (n : ℤ) (Int.natCast_nonneg _)

theorem zero : Mass 0 0 := by simpa using nat 0
theorem one : Mass 1 1 := by simpa using nat 1

theorem add (hp : Mass p a) (hr : Mass r b) : Mass (p+r) (a+b) := by
  obtain ⟨q,hq,hqa⟩ := hp
  obtain ⟨s,hs,hsb⟩ := hr
  refine ⟨q+s, fun m => ?_, by rw [map_add]; exact add_le_add hqa hsb⟩
  change |p.coeff m + r.coeff m| ≤ q.coeff m + s.coeff m
  exact (abs_add_le _ _).trans (add_le_add (hq m) (hs m))

theorem neg (hp : Mass p a) : Mass (-p) a := by
  obtain ⟨q,hq,hqa⟩ := hp
  refine ⟨q, fun m => ?_, hqa⟩
  change |-(p.coeff m)| ≤ q.coeff m
  rw [abs_neg]
  exact hq m

theorem sub (hp : Mass p a) (hr : Mass r b) : Mass (p-r) (a+b) := by
  rw [sub_eq_add_neg]
  exact hp.add hr.neg

theorem mul (hp : Mass p a) (hr : Mass r b) : Mass (p*r) (a*b) := by
  have ha := hp.nonneg
  obtain ⟨q,hq,hqa⟩ := hp
  obtain ⟨s,hs,hsb⟩ := hr
  have hs0 : 0 ≤ eval (fun _ => 1) s :=
    (show Mass r (eval (fun _ => 1) s) from ⟨s,hs,le_rfl⟩).nonneg
  refine ⟨q*s, fun m => ?_, by rw [map_mul]; exact mul_le_mul hqa hsb hs0 ha⟩
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hq _) (hs _) (abs_nonneg _) ((abs_nonneg _).trans (hq _))

theorem pow (hp : Mass p a) (k : ℕ) : Mass (p^k) (a^k) := by
  induction k with
  | zero => simpa using one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul hp

end Mass
end TentPoly
end Segments
