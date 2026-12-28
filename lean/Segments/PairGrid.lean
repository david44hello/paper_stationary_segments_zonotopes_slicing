-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PairRay

@[expose] public section
noncomputable section
namespace Segments
namespace Pair

set_option autoImplicit false
open Set MeasureTheory Filter Topology

/-! Certified upper sums for the integral of Phi in (pairdone).
An increasing partition in σ gives a decreasing partition in q.
All terms are explicit rational functions of the two σ endpoints. -/

variable {n N : ℕ} {x y : ℝ}

theorem Q_zero (n : ℕ) : Q n 0 = 1 := by simp [Q]
theorem Q_one (n : ℕ) : Q n 1 = 0 := by
  simpa only [sigma, ratio_zero n one_pos] using Q_sigma n (left_mem_Icc.mpr zero_le_one)

theorem Q_mem (n : ℕ) (hx : x ∈ Icc 0 1) : Q n x ∈ Icc 0 1 := by
  obtain ⟨q, hq, rfl⟩ := sigma_surjOn n hx
  rwa [Q_sigma n hq]

theorem Phi_Q (n : ℕ) (hx : x ∈ Icc 0 1) :
    Phi n (Q n x) = Q n x * (n + 1 + Q n x : ℝ)^2 * factor n x := by
  rw [Phi, sigma_Q n hx]

def upperTerm (n : ℕ) (x y : ℝ) : ℝ :=
  Q n x * (n + 1 + Q n x : ℝ)^2 * factor n x * (Q n x - Q n y)

theorem integral_le_upperTerm (hn : 0 < n) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (hxy : x ≤ y) :
    (∫ q in Q n y..Q n x, kernel n q) ≤ upperTerm n x y := by
  have h := (Q_strictAntiOn n).antitoneOn hx hy hxy
  calc
    _ ≤ ∫ _ in Q n y..Q n x, kernel n (Q n x) :=
      intervalIntegral.integral_mono_on h ((kernel_continuous hn).intervalIntegrable _ _)
        intervalIntegrable_const fun _ hq => kernel_mono hn hq.2
    _ = upperTerm n x y := by
      rw [intervalIntegral.integral_const, smul_eq_mul, kernel_eq n (Q_mem n hx), Phi_Q n hx,
        mul_comm, upperTerm]

theorem integral_Phi_le_sum (hn : 0 < n) (s : ℕ → ℝ) (h0 : s 0 = 0) (hN : s N = 1)
    (hs : MonotoneOn s (Icc 0 N)) :
    (∫ q in Icc 0 1, Phi n q) ≤ ∑ i ∈ Finset.range N, upperTerm n (s i) (s (i+1)) := by
  have hq : (∫ q in Icc 0 1, Phi n q) = ∫ q in (0:ℝ)..1, kernel n q := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun _ hx => (kernel_eq n hx).symm
  have ht := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k => Q n (s k)) (n := N) (μ := volume)
    (fun _ _ => (kernel_continuous hn).intervalIntegrable _ _)
  rw [h0, hN, Q_zero, Q_one] at ht
  rw [hq, intervalIntegral.integral_symm, ← ht, ← Finset.sum_neg_distrib]
  have hs' (i : ℕ) (hi : i ≤ N) : s i ∈ Icc (0:ℝ) 1 := by
    have him : i ∈ Icc 0 N := ⟨Nat.zero_le _, hi⟩
    exact ⟨h0 ▸ hs (left_mem_Icc.mpr (Nat.zero_le _)) him him.1,
      hN ▸ hs him (right_mem_Icc.mpr (Nat.zero_le _)) hi⟩
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [← intervalIntegral.integral_symm]
  exact integral_le_upperTerm hn (hs' i hi'.le) (hs' (i+1) hi')
    (hs ⟨Nat.zero_le _, hi'.le⟩ ⟨Nat.zero_le _, hi'⟩ (Nat.le_succ _))

theorem integral_Phi_le_grid (hn : 0 < n) (hN : 0 < N) :
    (∫ q in Icc 0 1, Phi n q) ≤
      ∑ i ∈ Finset.range N, upperTerm n (i/N : ℝ) ((i+1 : ℝ)/N) := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hs : MonotoneOn (fun i : ℕ => (i/N : ℝ)) (Icc 0 N) := by
    intro i _ j _ hij
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hN'.le
  simpa only [Nat.cast_add, Nat.cast_one] using
    integral_Phi_le_sum hn _ (by simp) (by simp [hN'.ne']) hs

/-- Apply to any rounded-up costs on the uniform σ-grid. -/
theorem integral_Phi_le_rounded (hn : 0 < n) (hN : 0 < N) (U : ℕ → ℝ)
    (hU : ∀ i < N, upperTerm n (i/N : ℝ) ((i+1 : ℝ)/N) ≤ U i) :
    (∫ q in Icc 0 1, Phi n q) ≤ ∑ i ∈ Finset.range N, U i :=
  (integral_Phi_le_grid hn hN).trans (Finset.sum_le_sum fun i hi => hU i (Finset.mem_range.mp hi))

end Pair
end Segments
