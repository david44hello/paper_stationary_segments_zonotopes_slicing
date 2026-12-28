-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Bound

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace TentPoly.Bound

open MvPolynomial

variable {k : ℕ} {m : ℤ}

theorem tab_apply {α : Type*} (f : Slot → α) (i : Slot) : tab f i = f i := by
  fin_cases i <;> rfl

theorem sorted2 {f : Slot → Slot → Poly}
    (hf : ∀ i j, Bound (f i j) k m) (a b : Slot) : Bound (sort2 (tab2 f) a b) k m := by
  have h (i j) : Bound (tab2 f i j) k m := by
    simp only [tab2, tab_apply]
    split
    · exact hf i j
    · exact (zero k).weaken (hf i j).mass.nonneg
  unfold sort2
  split <;> exact h _ _

theorem sorted3 {f : Slot → Slot → Slot → Poly}
    (hf : ∀ i j l, Bound (f i j l) k m) (a b c : Slot) :
    Bound (sort3 (tab3 f) a b c) k m := by
  have h (i j l) : Bound (tab3 f i j l) k m := by
    simp only [tab3, tab_apply]
    split
    · exact hf i j l
    · exact (zero k).weaken (hf i j l).mass.nonneg
  unfold sort3 insert3
  split_ifs <;> exact h _ _ _

theorem pairSum {f : Slot → Slot → Poly} (hf : ∀ i j, Bound (f i j) k m)
    (a b : Slot) : Bound (sum2 f a b) k (m+m) := (hf a b).add (hf b a)

theorem tripleSum {f : Slot → Slot → Slot → Poly} (hf : ∀ i j l, Bound (f i j l) k m)
    (a b c : Slot) : Bound (sum3 f a b c) k (6*m) := by
  rw [show 6*m = (m+m)+(m+m)+(m+m) by ring]
  exact ((pairSum (hf a) b c).add (pairSum (hf b) a c)).add (pairSum (hf c) b a)

theorem quadSum {f : Slot → Slot → Slot → Slot → Poly}
    (hf : ∀ i j l r, Bound (f i j l r) k m)
    (a b c d : Slot) : Bound (sum4 f a b c d) k (24*m) := by
  rw [show 24*m = 6*m+6*m+6*m+6*m by ring]
  exact (((tripleSum (hf a) b c d).add (tripleSum (hf b) a c d)).add
    (tripleSum (hf c) b a d)).add (tripleSum (hf d) b c a)

theorem permSum {f : Slot → Slot → Slot → Slot → Slot → Poly}
    (hf : ∀ i j l r s, Bound (f i j l r s) k m) : Bound (sum5 f) k (120*m) := by
  rw [show 120*m = 24*m+24*m+24*m+24*m+24*m by ring]
  exact ((((quadSum (hf 0) 1 2 3 4).add (quadSum (hf 1) 0 2 3 4)).add
    (quadSum (hf 2) 1 0 3 4)).add (quadSum (hf 3) 1 2 0 4)).add (quadSum (hf 4) 1 2 3 0)

theorem raw_bound {D E F : Slot → Poly} {G H : Slot → Slot → Poly}
    {I J : Slot → Slot → Slot → Poly}
    (hD : ∀ i, Bound (D i) 3 (2^22)) (hE : ∀ i, Bound (E i) 5 (2^28))
    (hF : ∀ i, Bound (F i) 7 (2^34)) (hG : ∀ i j, Bound (G i j) 6 (2^34))
    (hH : ∀ i j, Bound (H i j) 8 (2^40)) (hI : ∀ i j k, Bound (I i j k) 7 (2^39))
    (hJ : ∀ i j k, Bound (J i j k) 9 (2^45)) (a b c d e : Slot) :
    Bound (raw D E F G H I J a b c d e) 17 (2^102) := by
  have A := ((hE a).mul (hE b)).mul (hI c d e)
  have B := ((hE a).mul (hG b c)).mul (hG d e)
  have C := ((hD a).mul (hF b)).mul (hI c d e)
  have U := (((scalar 2).mul (hD a)).mul (hG b c)).mul (hH d e)
  have V := ((hD a).mul (hE b)).mul (hJ c d e)
  exact (((scalar 14).mul (A.sub B)).sub ((scalar 5).mul ((C.sub U).add V))).weaken
    (by decide +kernel)

theorem expansion {L : Poly} {t : Slot → Poly} (hL : Bound L 1 6)
    (ht : ∀ a, Bound (t a) 1 6) : Bound (atKnots L t) 17 (2^109) := by
  unfold atKnots
  dsimp only
  apply weaken (a := 120 * 2^102) _ (by decide +kernel)
  apply permSum
  apply raw_bound
  · intro i; rw [tab_apply]; exact bound_d hL (ht _)
  · intro i; rw [tab_apply]; exact bound_e hL (ht _)
  · intro i; rw [tab_apply]; exact bound_f hL (ht _)
  · exact sorted2 fun i j => bound_g hL (ht i) (ht j)
  · exact sorted2 fun i j => bound_h hL (ht i) (ht j)
  · exact sorted3 fun i j k => bound_i hL (ht i) (ht j) (ht k)
  · exact sorted3 fun i j k => bound_j hL (ht i) (ht j) (ht k)

/-- Absolute coefficient budget and exact degree for the integer expansion. -/
theorem main : Bound integerPolynomial 17 (2^109) := expansion bound_span bound_knot

end TentPoly.Bound
end Segments
