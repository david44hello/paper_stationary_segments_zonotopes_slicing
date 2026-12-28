-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PolynomialMap
public import Segments.PolynomialIntegral

@[expose] public section
noncomputable section

namespace Segments
namespace TentPoly

set_option autoImplicit false

open Set MeasureTheory

/-! Tabulated moments on a monotone tuple. The strict comparisons here are
between indices. The real inequalities passed to integration are weak. -/

variable {s : Slot → ℝ}

theorem pair_eq (hs : Monotone s) (hi : ∀ a, s a ∈ Ioo (-1 : ℝ) 1)
    {i : ℕ} {p q r : ℝ} (hp : p * ((i : ℝ)+1) = 180)
    (hq : q * ((i : ℝ)+2) = 180) (hr : r * ((i : ℝ)+3) = 180)
    {a b : Slot} (hab : a ≠ b) :
    sort2 (tab2 fun j k => U2 i p q r 1 (s j) (s k)) a b =
      360 * polarM2 i (T (s a)) (T (s b)) := by
  apply sort2_tab2 (g := fun j k => 360 * polarM2 i (T (s j)) (T (s k))) _ _ hab
  · exact fun j k hjk => U2_eq hp hq hr (hi j) (hi k) (hs hjk.le)
  · intro j k
    simp only [polarM2, mul_right_comm (_ ^ i : ℝ) (T (s j) _) (T (s k) _)]

theorem triple_eq (hs : Monotone s) (hi : ∀ a, s a ∈ Ioo (-1 : ℝ) 1)
    {i : ℕ} {p q r t : ℝ} (hp : p * ((i : ℝ)+1) = 120)
    (hq : q * ((i : ℝ)+2) = 120) (hr : r * ((i : ℝ)+3) = 120)
    (ht : t * ((i : ℝ)+4) = 120)
    {a b c : Slot} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    sort3 (tab3 fun j k l => U3 i p q r t 1 (s j) (s k) (s l)) a b c =
      360 * polarM3 i (T (s a)) (T (s b)) (T (s c)) := by
  apply sort3_tab3 (g := fun j k l => 360 * polarM3 i (T (s j)) (T (s k)) (T (s l)))
    _ _ _ hab hac hbc
  · exact fun j k l hjk hkl => U3_eq hp hq hr ht (hi j) (hi k) (hi l) (hs hjk.le) (hs hkl.le)
  · intro j k l
    simp only [polarM3, mul_right_comm (_ ^ i : ℝ) (T (s j) _) (T (s k) _)]
  · intro j k l
    simp only [polarM3, mul_right_comm (_ * T (s j) _) (T (s k) _) (T (s l) _)]

/-- At span one, undo the tabulation, then collect the three factors of
360 and the 120 from the definition of the polarization. -/
theorem atKnots_one (hs : Monotone s) (hi : ∀ a, s a ∈ Ioo (-1 : ℝ) 1) :
    atKnots 1 s = 120 * 360^3 * polarB (T ∘ s) := by
  have hD (a : Slot) : U1 0 360 180 1 (s a) = 360 * polarM1 0 (T (s a)) :=
    U1_eq (by norm_num) (by norm_num) (hi a)
  have hE (a : Slot) : U1 2 120 90 1 (s a) = 360 * polarM1 2 (T (s a)) :=
    U1_eq (by norm_num) (by norm_num) (hi a)
  have hF (a : Slot) : U1 4 72 60 1 (s a) = 360 * polarM1 4 (T (s a)) :=
    U1_eq (by norm_num) (by norm_num) (hi a)
  have hG {a b : Slot} (h : a ≠ b) := pair_eq hs hi (i := 1) (p := 90) (q := 60) (r := 45)
    (by norm_num) (by norm_num) (by norm_num) h
  have hH {a b : Slot} (h : a ≠ b) := pair_eq hs hi (i := 3) (p := 45) (q := 36) (r := 30)
    (by norm_num) (by norm_num) (by norm_num) h
  have hI {a b c : Slot} (h : a ≠ b) (k : a ≠ c) (l : b ≠ c) :=
    triple_eq hs hi (i := 0) (p := 120) (q := 60) (r := 40) (t := 30)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h k l
  have hJ {a b c : Slot} (h : a ≠ b) (k : a ≠ c) (l : b ≠ c) :=
    triple_eq hs hi (i := 2) (p := 40) (q := 30) (r := 24) (t := 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h k l
  have hsum : atKnots 1 s =
      ∑ σ : Equiv.Perm Slot, 360^3 * polarRaw ((T ∘ s) ∘ σ) := by
    simp only [atKnots, sum5_eq]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
    have h24 : σ 2 ≠ σ 4 := σ.injective.ne (by decide)
    have h34 : σ 3 ≠ σ 4 := σ.injective.ne (by decide)
    simp only [raw, tab_eq, hD, hE, hF, hG h12, hG h34, hH h34,
      hI h23 h24 h34, hJ h23 h24 h34, polarRaw, Function.comp_apply]
    ring
  rw [hsum, ← Finset.mul_sum, polarB]
  ring

/-- The six half-differences from the two walls and the five knots. -/
def gaps (s : Slot → ℝ) : Fin 6 → ℝ :=
  ![(s 0 + 1)/2, (s 1 - s 0)/2, (s 2 - s 1)/2,
    (s 3 - s 2)/2, (s 4 - s 3)/2, (1 - s 4)/2]

theorem gaps_nonneg (hs : Monotone s) (hi : ∀ a, s a ∈ Ioo (-1 : ℝ) 1) :
    ∀ i, 0 ≤ gaps s i := by
  intro i
  fin_cases i <;> simp [gaps]
  · linarith [(hi 0).1]
  · linarith only [hs (show (0 : Slot) ≤ 1 by decide)]
  · linarith only [hs (show (1 : Slot) ≤ 2 by decide)]
  · linarith only [hs (show (2 : Slot) ≤ 3 by decide)]
  · linarith only [hs (show (3 : Slot) ≤ 4 by decide)]
  · linarith only [(hi 4).2]

theorem span_gaps (s : Slot → ℝ) : span (gaps s) = 1 := by
  simp [span, gaps]
  ring

theorem knots_gaps (s : Slot → ℝ) : knots 1 (gaps s) = s := by
  funext i
  fin_cases i <;> simp [knots, gaps] <;> ring

theorem P_gaps (hs : Monotone s) (hi : ∀ a, s a ∈ Ioo (-1 : ℝ) 1) :
    P (gaps s) = 120 * 360^3 * (∏ i, (1 - s i ^ 2)) * polarTent s := by
  have he : T ∘ s = fun i x => (1 - s i ^ 2) * (tent ∘ s) i x := rfl
  simp only [P, span_gaps, knots_gaps, atKnots_one hs hi, he, polarB_scale, polarTent,
    mul_assoc]

/-- The only remaining input for the sign in Appendix A.3 is polynomial
nonnegativity on the nonnegative real orthant. -/
theorem polarNonneg_of_nonneg (h : Nonneg) : PolarNonneg := by
  intro s hs hi
  have hn := h (gaps s) (gaps_nonneg hs hi)
  rw [P_gaps hs hi] at hn
  have hp : 0 < ∏ i, (1 - s i ^ 2) := by
    refine Finset.prod_pos fun i _ => ?_
    rw [show 1 - s i ^ 2 = (1 + s i) * (1 - s i) by ring]
    exact mul_pos (by linarith [(hi i).1]) (by linarith [(hi i).2])
  exact nonneg_of_mul_nonneg_right hn (by positivity)

/-- The same reduction stated directly for the polynomial over ℤ. -/
theorem polarNonneg_of_eval₂
    (h : ∀ d : Fin 6 → ℝ, (∀ i, 0 ≤ d i) →
      0 ≤ MvPolynomial.eval₂Hom (Int.castRingHom ℝ) d integerPolynomial) :
    PolarNonneg := by
  apply polarNonneg_of_nonneg
  intro d hd
  rw [← eval₂_integerPolynomial]
  exact h d hd

end TentPoly
end Segments
