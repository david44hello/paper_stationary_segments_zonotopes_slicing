/-
Copyright (c) 2026 Weiyi Wang, Jonathan Ho, The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Weiyi Wang, Jonathan Ho, The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Real. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Segments.Ext.TauCeti.Topology.Algebra.Group.Pointwise

/-!
# One-dimensional Brunn–Minkowski inequality

For two nonempty subsets of the real line, one of them Lebesgue-measurable, the outer volume
of their Minkowski sum is at least the sum of their (outer) volumes. No measurability of the
other set or of the Minkowski sum is required, and the inequality includes zero and infinite
volumes. Nonemptiness is essential: adding the empty set to a positive-volume set gives the empty
set.

The compact-set and Borel-set arguments are adapted from Weiyi Wang and Jonathan Ho's
[Mathlib PR #44802](https://github.com/leanprover-community/mathlib4/pull/44802), originating
in [Jonathan Ho's isoperimetric formalization](https://github.com/hojonathanho/isoperimetric).
The proof translates the compact sets so that their extreme points meet at zero; the two
translates have null intersection and their union lies in their Minkowski sum. Inner
regularity then gives the Borel-set inequality. For an arbitrary set `A` and a compact set `K`,
outer regularity gives an open set `U ⊇ A + K` of almost minimal volume; the open set of
translations carrying `K` into `U` contains `A`, so the Borel-set inequality bounds the volume
of `A` plus that of `K` by that of `U`. Inner regularity of a measurable subset with the same
volume then extends this to a Lebesgue-measurable second set. The weighted form uses Mathlib's
`Measure.addHaar_smul`.

This is the one-dimensional set inequality used in the Prékopa–Leindler argument.
Adding an open interval shows that the open `ρ`-neighbourhood of any nonempty set of reals is
longer than the set by at least `2 ρ` (`TauCeti.Real.volume_add_le_volume_thickening`).

## References

* Terence Tao, [The Brunn–Minkowski inequality for nilpotent groups]
  (https://terrytao.wordpress.com/2011/09/16/the-brunn-minkowski-inequality-for-nilpotent-groups/),
  for the one-dimensional set argument and its role in the functional inequality.
-/

public section

open Set _root_.MeasureTheory
open scoped Pointwise ENNReal

namespace TauCeti.Real

/-- One-dimensional **Brunn–Minkowski theorem** for compact sets. -/
theorem volume_add_volume_le_of_isCompact {A B : Set ℝ} (hAn : A.Nonempty) (hAc : IsCompact A)
    (hBn : B.Nonempty) (hBc : IsCompact B) : volume A + volume B ≤ volume (A + B) :=
  calc
    _ = volume (A + {-sSup A}) + volume (B + {-sInf B}) := by simp
    _ = volume ((A + {-sSup A}) ∪ (B + {-sInf B})) +
        volume ((A + {-sSup A}) ∩ (B + {-sInf B})) := by
      rw [measure_union_add_inter _ (hBc.add isCompact_singleton).measurableSet]
    _ ≤ volume ((A + {-sSup A}) ∪ (B + {-sInf B})) := by
      suffices (A + {-sSup A}) ∩ (B + {-sInf B}) ⊆ {0} by
        grw [this]
        simp
      refine fun x ⟨hA, hB⟩ ↦ le_antisymm ?_ ?_
      · exact nonpos_of_add_le_left <| le_csSup hAc.bddAbove <| by simpa using hA
      · exact nonneg_of_le_add_left <| csInf_le hBc.bddBelow <| by simpa using hB
    _ ≤ volume ((A + {-sSup A}) + (B + {-sInf B})) := by
      refine measure_mono <| Set.union_subset_iff.mpr ⟨?_, ?_⟩
      · exact Set.subset_add_left _ (by simpa using hBc.sInf_mem hBn)
      · exact Set.subset_add_right _ (by simpa using hAc.sSup_mem hAn)
    _ = _ := by
      rw [add_add_add_comm]
      simp

/-- One-dimensional **Brunn–Minkowski theorem** for Borel sets, with outer volume on the
right. The sum need not be Borel, and the input sets may have infinite volume. -/
theorem volume_add_volume_le {A B : Set ℝ} (hAn : A.Nonempty) (hAm : MeasurableSet A)
    (hBn : B.Nonempty) (hBm : MeasurableSet B) : volume A + volume B ≤ volume (A + B) := by
  obtain ⟨a, ha⟩ := hAn
  obtain ⟨b, hb⟩ := hBn
  by_cases hA : volume A = ∞
  · trans volume (A + {b})
    · simp [hA]
    · gcongr
      simpa using hb
  by_cases hB : volume B = ∞
  · trans volume ({a} + B)
    · simp [hB]
    · gcongr
      simpa using ha
  calc
    _ = (⨆ (K) (_ : K ⊆ A) (_ : IsCompact K), volume K) +
        (⨆ (K) (_ : K ⊆ B) (_ : IsCompact K), volume K) := by
      rw [hAm.measure_eq_iSup_isCompact_of_ne_top hA, hBm.measure_eq_iSup_isCompact_of_ne_top hB]
    _ ≤ ⨆ (K) (_ : K ⊆ A) (_ : IsCompact K) (L) (_ : L ⊆ B) (_ : IsCompact L),
        volume K + volume L := by
      simp_rw [iSup_and']
      refine ENNReal.biSup_add_biSup_le' ⟨∅, by simp⟩ ⟨∅, by simp⟩ fun K hK L hL ↦ ?_
      aesop (add safe [le_iSup_of_le])
    _ ≤ _ := by
      refine iSup₂_le fun K hKA ↦ iSup₂_le fun hK L ↦ iSup₂_le fun hLB hL ↦ ?_
      trans volume (K ∪ {a}) + volume (L ∪ {b})
      · gcongr <;> simp
      grw [volume_add_volume_le_of_isCompact (by simp) (hK.union isCompact_singleton)
        (by simp) (hL.union isCompact_singleton), Set.union_subset hKA (by simpa using ha),
        Set.union_subset hLB (by simpa using hb)]

/-- One-dimensional **Brunn–Minkowski theorem** for a Lebesgue-measurable set `B` and an
arbitrary set `A`, with outer volume for `A` and for the sum. No finiteness or measurability of
the sum is assumed. -/
theorem volume_add_volume_le_of_nullMeasurableSet {A B : Set ℝ} (hAn : A.Nonempty)
    (hBn : B.Nonempty) (hBm : NullMeasurableSet B volume) :
    volume A + volume B ≤ volume (A + B) := by
  obtain ⟨b, hb⟩ := hBn
  -- For compact `K`, an open set `U ⊇ A + K` of almost minimal volume contains `V + K` for an
  -- open set `V ⊇ A`.
  have hcpt {K : Set ℝ} (hKn : K.Nonempty) (hK : IsCompact K) :
      volume A + volume K ≤ volume (A + K) := by
    refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    obtain ⟨U, hAKU, hU, hUr⟩ := (A + K).exists_isOpen_lt_of_lt r hr
    obtain ⟨V, hV, hAV, hVKU⟩ := hK.exists_isOpen_superset_add_subset hU hAKU
    calc volume A + volume K ≤ volume V + volume K := by gcongr
      _ ≤ volume (V + K) := volume_add_volume_le (hAn.mono hAV) hV.measurableSet hKn
          hK.measurableSet
      _ ≤ r := (measure_mono hVKU).trans hUr.le
  -- Inner regularity of a measurable representative of `B` reduces to the compact case.
  obtain ⟨L, hLB, hLm, hL⟩ := hBm.exists_measurable_subset_ae_eq
  rw [← measure_congr hL, hLm.measure_eq_iSup_isCompact]
  simp_rw [iSup_and']
  rw [ENNReal.add_biSup' ⟨∅, by simp⟩]
  -- Adjoin a point of `B`, retaining nonemptiness of the compact set.
  refine iSup₂_le fun K ⟨hKL, hKc⟩ ↦ calc
    volume A + volume K ≤ volume A + volume (K ∪ {b}) := by gcongr; exact subset_union_left
    _ ≤ volume (A + (K ∪ {b})) := hcpt (by simp) (hKc.union isCompact_singleton)
    _ ≤ volume (A + B) := by grw [union_subset (hKL.trans hLB) (singleton_subset_iff.2 hb)]

/-- Weighted one-dimensional **Brunn–Minkowski theorem** for a Lebesgue-measurable set `B` and
an arbitrary set `A`, with outer volumes. The coefficients may vanish or be negative (a negative
coefficient contributes `0`); extended multiplication uses `0 * ∞ = 0`. Taking `c = 1 - θ` and
`d = θ` gives the convex-combination form for every `θ ∈ [0,1]`. -/
theorem mul_volume_add_mul_volume_le {A B : Set ℝ} (hAn : A.Nonempty) (hBn : B.Nonempty)
    (hBm : NullMeasurableSet B volume) {c d : ℝ} :
    ENNReal.ofReal c * volume A + ENNReal.ofReal d * volume B ≤
      volume (c • A + d • B) := by
  have h := volume_add_volume_le_of_nullMeasurableSet (hAn.smul_set (a := c)) hBn.smul_set
    (MeasureTheory.NullMeasurableSet.const_smul hBm d)
  simp only [Measure.addHaar_smul, Module.finrank_self, pow_one] at h
  exact le_trans (add_le_add
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_abs_self c)) _)
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_abs_self d)) _)) h

end TauCeti.Real
