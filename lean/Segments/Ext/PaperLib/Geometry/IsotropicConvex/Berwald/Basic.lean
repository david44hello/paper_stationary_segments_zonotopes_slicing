-- Taken from https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module PaperLib.Geometry.IsotropicConvex.Berwald.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import Segments.Ext.PaperLib.Geometry.IsotropicConvex.PConcave
import Segments.Ext.TauCeti.Analysis.SpecialFunctions.Beta.Basic
import Segments.Ext.TauCeti.Analysis.SpecialFunctions.Pow.Integral
import Segments.Ext.TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import Segments.Ext.TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
public import Segments.Ext.TauCeti.Analysis.Convex.LogConcave
public import Segments.Ext.TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Real Binomial Coefficients, Harmonic-Mean Inequality, and Ball-Body Monotonicity

This module develops three foundational components of convex-geometric analysis under standard Lean
axioms (upon which `PaperLib.Geometry.IsotropicConvex.Berwald.Inequality` and
`PaperLib.Geometry.IsotropicConvex.Berwald.FullRange` build continuous Berwald's inequality):

- **Real binomial extension (`Convex.realBinom`)**: $\binom{n + p}{n}$ defined via
  `Ring.choose ((n : ℝ) + p) n`, with product, Gamma, and Beta representations,
  positivity and monotonicity for $p > -1$, the asymptotic
  $\binom{n + q}{n}^{1/q} \to 1$ as $q \to \infty$,
  exact cone-moment integrals on $(0, 1)$ and $(0, m)$, and Zhang-type identities.
- **One-dimensional harmonic-mean integral inequality (`Convex.negPowerMean_lintegral_Ioi_le`,
  `Convex.negPowerMean_integral_Ioi_le`)**: the Borell--Brascamp--Lieb / BGVV 1D inequality for
  weighted negative power means
  $M_{-\gamma}^{(\lambda)}(r, s) = (\lambda r^{-\gamma} + (1 - \lambda) s^{-\gamma})^{-1/\gamma}$
  ($\gamma > 0$), proved via quantile transport and 1D monotone change of variables without
  requiring log-concavity or measurability of the target function.
- **Ball-body $L_{-1/p}$-concavity and moment monotonicity**: sharp $L_{-1/p}$-concavity of
  Keith Ball's ray integral $x \mapsto I_p(g, x)$ for log-concave $g$, normalized exponential
  crossing moment monotonicity on $(0, \infty)$, and Gamma-normalized inclusion monotonicity
  $\Gamma(q + 1)^{-1/q} K_q(g) \subseteq \Gamma(p + 1)^{-1/p} K_p(g)$.

## Main declarations

- **Part 1 (Real binomial coefficients)**: `Convex.realBinom`,
  `Convex.realBinom_eq_prod_div_factorial`, `Convex.realBinom_eq_gamma_div`, `Convex.realBinom_pos`,
  `Convex.tendsto_realBinom_rpow_inv_atTop`, `Convex.realBinom_mul_integral_cone`,
  `Convex.realBinom_mul_integral_Ioi_cone`, `Convex.realBinom_mul_integral_dual_cone`.
- **Part 2 (1D harmonic-mean integral inequality)**: `Convex.negPowerMean`,
  `Convex.negPowerMean_lintegral_Ioi_le`, `Convex.negPowerMean_integral_Ioi_le`.
- **Part 3 (Ball-body monotonicity for log-concave functions)**:
  `Convex.ballBodyIntegral_negPowerMean_le_of_logConcave`,
  `Convex.rpow_inv_gamma_integral_Ioi_le_of_logConcave`,
  `Convex.ballBodyIntegral_rpow_inv_gamma_le_of_logConcave`,
  `Convex.ballBody_norm_subset_of_logConcave`.

## References

* David Alonso-Gutiérrez, Eduardo Lucas, Javier Martín Goñi, *A discrete approach to Zhang's
  projection inequality*, arXiv:2509.14986 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter _root_.MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Convex

/-! ### Part 1: Real binomial coefficients $\binom{n + p}{n}$ -/

section RealBinom

/-- The real binomial extension $\binom{n + p}{n} = \mathrm{Ring.choose}((n : \mathbb{R}) + p,\, n)$
for $n \in \mathbb{N}$ and $p \in \mathbb{R}$. -/
noncomputable def realBinom (n : ℕ) (p : ℝ) : ℝ :=
  Ring.choose ((n : ℝ) + p) n

/-- Definitional unfolding of `Convex.realBinom`. -/
theorem realBinom_def (n : ℕ) (p : ℝ) :
    realBinom n p = Ring.choose ((n : ℝ) + p) n :=
  rfl

@[simp, grind =]
theorem realBinom_zero (p : ℝ) : realBinom 0 p = 1 := by
  simp [realBinom_def]

private lemma smeval_ascPochhammer_eq_prod (r : ℝ) (n : ℕ) :
    (ascPochhammer ℕ n).smeval r = ∏ j ∈ Finset.range n, (r + (j : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.smeval_mul, ih,
      Finset.prod_range_succ, Polynomial.smeval_add, Polynomial.smeval_X,
      Polynomial.smeval_natCast, pow_zero, pow_one, nsmul_eq_mul, mul_one]

/-- Product representation $\binom{n + p}{n} = \frac{1}{n!} \prod_{j=0}^{n-1} (p + 1 + j)$. -/
theorem realBinom_eq_prod_div_factorial (n : ℕ) (p : ℝ) :
    realBinom n p = (∏ j ∈ Finset.range n, (p + 1 + (j : ℝ))) / (Nat.factorial n : ℝ) := by
  rw [realBinom_def, Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    show (n : ℝ) + p - (n : ℝ) + 1 = p + 1 by ring, smeval_ascPochhammer_eq_prod, smul_eq_mul,
    div_eq_inv_mul]

/-- Step recursion in `n`: $\binom{n + 1 + p}{n + 1} = \frac{p + 1 + n}{n + 1} \binom{n + p}{n}$. -/
theorem realBinom_succ (n : ℕ) (p : ℝ) :
    realBinom (n + 1) p = (p + 1 + (n : ℝ)) / ((n : ℝ) + 1) * realBinom n p := by
  rw [realBinom_eq_prod_div_factorial, realBinom_eq_prod_div_factorial,
    Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), (by positivity : (n : ℝ) + 1 ≠ 0)]

/-- Positivity of $\binom{n + p}{n}$ for $p > -1$. -/
theorem realBinom_pos (n : ℕ) {p : ℝ} (hp : -1 < p) : 0 < realBinom n p := by
  rw [realBinom_eq_prod_div_factorial]
  refine div_pos (Finset.prod_pos fun j _ ↦ ?_) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- Gamma representation $\binom{n + p}{n} = \frac{\Gamma(1 + n + p)}{\Gamma(1 + n)\Gamma(1 + p)}$
for $p > -1$. -/
theorem realBinom_eq_gamma_div (n : ℕ) {p : ℝ} (hp : -1 < p) :
    realBinom n p =
      Real.Gamma (1 + (n : ℝ) + p) / (Real.Gamma (1 + (n : ℝ)) * Real.Gamma (1 + p)) := by
  induction n with
  | zero =>
    have hΓp : Real.Gamma (1 + p) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    simp [Real.Gamma_one, hΓp]
  | succ n ih =>
    rw [realBinom_succ, ih]
    have hnp : (0 : ℝ) < 1 + (n : ℝ) + p := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hn1 : (0 : ℝ) < 1 + (n : ℝ) := by positivity
    have h1 : Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) + p) =
        (1 + (n : ℝ) + p) * Real.Gamma (1 + (n : ℝ) + p) := by
      rw [show 1 + ((n + 1 : ℕ) : ℝ) + p = (1 + (n : ℝ) + p) + 1 by push_cast; ring]
      exact Real.Gamma_add_one hnp.ne'
    have h2 : Real.Gamma (1 + ((n + 1 : ℕ) : ℝ)) =
        (1 + (n : ℝ)) * Real.Gamma (1 + (n : ℝ)) := by
      rw [show 1 + ((n + 1 : ℕ) : ℝ) = (1 + (n : ℝ)) + 1 by push_cast; ring]
      exact Real.Gamma_add_one hn1.ne'
    rw [h1, h2]
    have hΓ1 : Real.Gamma (1 + (n : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hn1).ne'
    have hΓp : Real.Gamma (1 + p) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hΓ1, hΓp, hn1.ne']
    ring

/-- Beta representation valid for all $n \in \mathbb{N}$:
$\binom{n + p}{n} = \bigl((n + p + 1) \cdot B(n + 1, p + 1)\bigr)^{-1}$ for $p > -1$. -/
theorem realBinom_eq_inv_add_mul_beta_add_one (n : ℕ) {p : ℝ} (hp : -1 < p) :
    realBinom n p = (((n : ℝ) + p + 1) * ProbabilityTheory.beta ((n : ℝ) + 1) (p + 1))⁻¹ := by
  rw [realBinom_eq_gamma_div n hp, ProbabilityTheory.beta]
  have hnp : (0 : ℝ) < 1 + (n : ℝ) + p := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hsum : (0 : ℝ) < (n : ℝ) + p + 1 := by linarith
  have hΓ : Real.Gamma ((n : ℝ) + 1 + (p + 1)) =
      (1 + (n : ℝ) + p) * Real.Gamma (1 + (n : ℝ) + p) := by
    rw [show (n : ℝ) + 1 + (p + 1) = (1 + (n : ℝ) + p) + 1 by ring]
    exact Real.Gamma_add_one hnp.ne'
  rw [hΓ, show (n : ℝ) + 1 = 1 + (n : ℝ) by ring, show p + 1 = 1 + p by ring]
  have h1 : Real.Gamma (1 + (n : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h2 : Real.Gamma (1 + p) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h3 : Real.Gamma (1 + (n : ℝ) + p) ≠ 0 := (Real.Gamma_pos_of_pos hnp).ne'
  field_simp [hsum.ne', h1, h2, h3]
  ring

/-- Cone moment on $[0, 1]$: $\binom{n + q}{n} \int_0^1 q s^{q - 1} (1 - s)^n\,ds = 1$ for
$q > 0$. -/
theorem realBinom_mul_integral_cone (n : ℕ) {q : ℝ} (hq : 0 < q) :
    realBinom n q * ∫ s in (0 : ℝ)..1, q * s ^ (q - 1) * (1 - s) ^ n = 1 := by
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow hq (by positivity : (0 : ℝ) < (n : ℝ) + 1)
  have hint : ∫ s in (0 : ℝ)..1, q * s ^ (q - 1) * (1 - s) ^ n =
      q * ProbabilityTheory.beta q ((n : ℝ) + 1) := by
    rw [← hbeta, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [mul_assoc, ← Real.rpow_natCast (1 - s) n, show (n : ℝ) + 1 - 1 = (n : ℝ) by ring]
  rw [hint, ProbabilityTheory.beta_comm, realBinom_eq_inv_add_mul_beta_add_one n (by linarith)]
  have hadd : ProbabilityTheory.beta ((n : ℝ) + 1) (q + 1) =
      (q / ((n : ℝ) + 1 + q)) * ProbabilityTheory.beta ((n : ℝ) + 1) q := by
    rw [ProbabilityTheory.beta_comm, ProbabilityTheory.beta_add_one_left hq.ne' (by positivity),
      ProbabilityTheory.beta_comm, add_comm q ((n : ℝ) + 1)]
  rw [hadd]
  have hpos : 0 < ProbabilityTheory.beta ((n : ℝ) + 1) q :=
    ProbabilityTheory.beta_pos (by positivity) hq
  have hsum : (n : ℝ) + q + 1 ≠ 0 := by positivity
  have hsum' : (n : ℝ) + 1 + q ≠ 0 := by positivity
  field_simp [hpos.ne', hq.ne', hsum, hsum']
  ring

/-- Half-line indicator cone moment for $q > 0$:
$\binom{n + q}{n} \int_0^\infty \mathbf{1}_{[0, 1]}(s)\, q s^{q - 1} (1 - s)^n\,ds = 1$. -/
theorem realBinom_mul_integral_Ioi_cone (n : ℕ) {q : ℝ} (hq : 0 < q) :
    realBinom n q *
      ∫ s in Ioi (0 : ℝ),
        (Icc (0 : ℝ) 1).indicator (fun s ↦ q * s ^ (q - 1) * (1 - s) ^ n) s = 1 := by
  have hIoc : ∫ s in Ioi (0 : ℝ),
      (Icc (0 : ℝ) 1).indicator (fun s ↦ q * s ^ (q - 1) * (1 - s) ^ n) s =
      ∫ s in (0 : ℝ)..1, q * s ^ (q - 1) * (1 - s) ^ n := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Icc,
      show Ioi (0 : ℝ) ∩ Icc 0 1 = Ioc 0 1 by
        ext x; simp only [mem_inter_iff, mem_Ioi]
        exact ⟨fun ⟨hx0, hx⟩ ↦ ⟨hx0, hx.2⟩, fun ⟨hx0, hx1⟩ ↦ ⟨hx0, hx0.le, hx1⟩⟩]
  rw [hIoc, realBinom_mul_integral_cone n hq]

/-- Scaled half-line cone moment for $q > 0$ and $m > 0$. -/
theorem realBinom_mul_integral_scaled_cone (n : ℕ) {q m : ℝ} (hq : 0 < q) (hm : 0 < m) :
    realBinom n q *
      ∫ r in Ioi (0 : ℝ),
        (Icc (0 : ℝ) m).indicator (fun r ↦ q * r ^ (q - 1) * (1 - r / m) ^ n) r = m ^ q := by
  have hsub : ∫ r in Ioi (0 : ℝ),
      (Icc (0 : ℝ) m).indicator (fun r ↦ q * r ^ (q - 1) * (1 - r / m) ^ n) r =
      m ^ q * ∫ s in Ioi (0 : ℝ),
        (Icc (0 : ℝ) 1).indicator (fun s ↦ q * s ^ (q - 1) * (1 - s) ^ n) s := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi'
      (fun r ↦ (Icc (0 : ℝ) m).indicator (fun r ↦ q * r ^ (q - 1) * (1 - r / m) ^ n) r) 0 hm
    simp only [mul_zero, smul_eq_mul] at hcomp
    have hmq : m ^ q = m * m ^ (q - 1) := by
      rw [show m * m ^ (q - 1) = m ^ (1 : ℝ) * m ^ (q - 1) by rw [Real.rpow_one],
        ← Real.rpow_add hm, add_sub_cancel]
    calc
      ∫ r in Ioi (0 : ℝ),
          (Icc (0 : ℝ) m).indicator (fun r ↦ q * r ^ (q - 1) * (1 - r / m) ^ n) r
        = m * ∫ s in Ioi (0 : ℝ),
            (Icc (0 : ℝ) m).indicator (fun r ↦ q * r ^ (q - 1) * (1 - r / m) ^ n) (m * s) :=
          hcomp.symm
      _ = m * ∫ s in Ioi (0 : ℝ),
            m ^ (q - 1) *
              (Icc (0 : ℝ) 1).indicator (fun s ↦ q * s ^ (q - 1) * (1 - s) ^ n) s := by
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
          by_cases hs1 : s ≤ 1
          · have hm_mem : m * s ∈ Icc (0 : ℝ) m :=
              ⟨mul_nonneg hm.le hs.le, mul_le_of_le_one_right hm.le hs1⟩
            have h1_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.le, hs1⟩
            rw [indicator_of_mem hm_mem, indicator_of_mem h1_mem, mul_div_cancel_left₀ _ hm.ne',
              Real.mul_rpow hm.le hs.le]
            ring
          · have hm_nmem : m * s ∉ Icc (0 : ℝ) m := fun h ↦
              hs1 (by nlinarith [h.2])
            have h1_nmem : s ∉ Icc (0 : ℝ) 1 := fun h ↦ hs1 h.2
            rw [indicator_of_notMem hm_nmem, indicator_of_notMem h1_nmem, mul_zero]
      _ = m * (m ^ (q - 1) * ∫ s in Ioi (0 : ℝ),
            (Icc (0 : ℝ) 1).indicator (fun s ↦ q * s ^ (q - 1) * (1 - s) ^ n) s) := by
          rw [integral_const_mul]
      _ = m ^ q * ∫ s in Ioi (0 : ℝ),
            (Icc (0 : ℝ) 1).indicator (fun s ↦ q * s ^ (q - 1) * (1 - s) ^ n) s := by
          rw [← mul_assoc, ← hmq]
  rw [hsub, mul_left_comm, realBinom_mul_integral_Ioi_cone n hq, mul_one]

end RealBinom

/-! ### Part 2: One-dimensional harmonic-mean integral inequality -/

/-! ### Part 3: Ball-body $L_{-1/p}$-concavity, monotonicity, and volume bounds -/

end Convex
