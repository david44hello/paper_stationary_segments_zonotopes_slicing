-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Packed
public import Segments.Correction

@[expose] public section
noncomputable section

namespace Segments
namespace Packed

set_option autoImplicit false

open Finset MvPolynomial

/-! The six weights separate all monomials of degree 17.
The low part of each code records two pair totals in base 18. The high part
separates the possible splits of all three pairs. -/

private theorem small_lattice {i j k : ℤ} (he : 61 * i + 65 * j + 70 * k = 0)
    (hb : |i| + |j| + |k| ≤ 17) : i = 0 ∧ j = 0 ∧ k = 0 := by
  have := le_abs_self i
  have := neg_le_abs i
  have := le_abs_self j
  have := neg_le_abs j
  have := le_abs_self k
  have := neg_le_abs k
  obtain ⟨s, hs⟩ : ∃ s : ℤ, i + j + k = s := ⟨_, rfl⟩
  -- Centering the weights gives 131 s = 9 i + j - 9 k.
  have hcenter : 131 * s = 9 * i + j - 9 * k := by omega
  obtain ⟨hl, hu⟩ : -1 ≤ s ∧ s ≤ 1 := by omega
  -- Since 4 j + 9 k = -61 s, we have k ≡ -s modulo 4.
  obtain ⟨t, ht⟩ : ∃ t : ℤ, k = 4 * t - s := ⟨-15 * s - j - 2 * k, by omega⟩
  have hi : i = 15 * s + 5 * t := by omega
  have hj : j = -13 * s - 9 * t := by omega
  interval_cases s <;> omega

private theorem parts_eq {a b c d u v : ℕ} (hab : a + b ≤ 17) (hcd : c + d ≤ 17)
    (he : a + 18 * b + 307 * u = c + 18 * d + 307 * v) :
    a = c ∧ b = d ∧ u = v := by
  have hu : u = v := by omega
  omega

private theorem code_eq (m : Fin 6 →₀ ℕ) :
    code TentPoly.weights m =
      m 1 + m 4 + 18 * (m 2 + m 5) + 307 * (61 * m 3 + 65 * m 4 + 70 * m 5) := by
  simp [code, TentPoly.weights, Fin.sum_univ_succ]
  ring

private theorem sum_eq (p : MvPolynomial (Fin 6) ℤ) (hp : p.IsHomogeneous 17)
    {m : Fin 6 →₀ ℕ} (hm : m ∈ p.support) :
    m 0 + m 1 + m 2 + m 3 + m 4 + m 5 = 17 := by
  have h : ∑ i, m i = 17 := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
    exact (hp.degree_eq_sum_deg_support hm).symm
  simpa [Fin.sum_univ_succ, ← add_assoc] using h

/-- Every support monomial has code at most 17 times the largest weight. -/
theorem code_lt (p : MvPolynomial (Fin 6) ℤ) (hp : p.IsHomogeneous 17) :
    ∀ m ∈ p.support, code TentPoly.weights m < 365637 := by
  intro m hm
  rw [code_eq]
  have := sum_eq p hp hm
  omega

private theorem diff_le_pair {a b c d : ℕ} (he : a + b = c + d) :
    |(b : ℤ) - d| ≤ (a : ℤ) + b := by
  rw [abs_le]
  omega

/-- No two degree-17 monomials on the support have the same code. -/
theorem code_injOn (p : MvPolynomial (Fin 6) ℤ) (hp : p.IsHomogeneous 17) :
    Set.InjOn (code TentPoly.weights) ↑p.support := by
  intro m hm n hn he
  have hdm := sum_eq p hp hm
  have hdn := sum_eq p hp hn
  have hm' : m 1 + m 4 + (m 2 + m 5) ≤ 17 := by clear * - hdm; omega
  have hn' : n 1 + n 4 + (n 2 + n 5) ≤ 17 := by clear * - hdn; omega
  rw [code_eq, code_eq] at he
  obtain ⟨h14, h25, hhigh⟩ := parts_eq hm' hn' he
  have h03 : m 0 + m 3 = n 0 + n 3 := by
    clear * - h14 h25 hdm hdn
    omega
  have hb : |(m 3 : ℤ) - n 3| + |(m 4 : ℤ) - n 4| + |(m 5 : ℤ) - n 5| ≤ 17 := by
    refine le_trans (add_le_add (add_le_add (diff_le_pair h03) (diff_le_pair h14))
      (diff_le_pair h25)) ?_
    clear * - hdm
    omega
  obtain ⟨hi, hj, hk⟩ := small_lattice (by clear * - hhigh; omega) hb
  clear * - h03 h14 h25 hi hj hk
  ext l
  fin_cases l
  · change m 0 = n 0
    omega
  · change m 1 = n 1
    omega
  · change m 2 = n 2
    omega
  · change m 3 = n 3
    omega
  · change m 4 = n 4
    omega
  · change m 5 = n 5
    omega

end Packed
end Segments
