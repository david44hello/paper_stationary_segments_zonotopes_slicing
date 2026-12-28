-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs
public import Segments.ZonotopeStationary
public import Segments.ZonotopeVolume
public import Segments.ZonotopeProduct

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
namespace Segments

namespace Zono

variable {n m : ℕ}

/-- Padding by zero generators shows that the cube participates in every
fixed-length maximum under consideration. -/
theorem cube_list (hnm : n ≤ m) :
    ∃ a : Fin m → Vec n, Submodule.span ℝ (range a) = ⊤ ∧ zonotope a = cube n := by
  induction m, hnm using Nat.le_induction with
  | base =>
    let a := (1 : Mat n).col
    have h : matrix a = 1 := rfl
    refine ⟨a, (span_iff _).mpr ?_, ?_⟩
    · exact fun x => ⟨x, by rw [Matrix.mulVecLin_apply, h, Matrix.one_mulVec]⟩
    · rw [image_cube, h]
      simp
  | succ m _ ih =>
    obtain ⟨a, ha, he⟩ := ih
    let d : Fin (m+1) → Vec n := Fin.cons (α := fun _ => Vec n) 0 a
    have hd : d ∘ (0 : Fin (m+1)).succAbove = a := by ext; simp [d]
    have hz : Function.update d 0 0 = d :=
      by rw [← show d 0 = 0 from rfl, Function.update_eq_self]
    refine ⟨d, top_unique ?_, ?_⟩
    · rw [← ha]
      exact Submodule.span_mono (by rw [← hd]; exact Set.range_comp_subset_range _ _)
    · exact (congrArg zonotope hz.symm).trans ((erase d 0).trans (by rw [hd, he]))

theorem max_ge_one {a : Fin m → Vec n} (ha : Submodule.span ℝ (range a) = ⊤)
    (hm : Maximizes a) : 1 ≤ iso (zonotope a) := by
  obtain ⟨d, hd, he⟩ := cube_list (card_le ha)
  simpa [he, iso_cube] using hm d hd

def SharpAt (n : ℕ) : Prop :=
  ∀ {m : ℕ}, m ≤ n + 6 → ∀ a : Fin m → Vec n, Submodule.span ℝ (range a) = ⊤ →
    iso (zonotope a) ≤ 1 ∧ (iso (zonotope a) = 1 ↔ Parallelepiped (zonotope a))

theorem of_maxima (h : ∀ {m : ℕ}, m ≤ n + 6 → ∀ a : Fin m → Vec n,
    Submodule.span ℝ (range a) = ⊤ → Maximizes a → Parallelepiped (zonotope a)) :
    SharpAt n := by
  intro m hm a ha
  obtain ⟨z, hz, hmax⟩ := attain ha
  have he := iso_para (h hm z hz hmax)
  refine ⟨(hmax a ha).trans he.le, ?_, iso_para⟩
  intro hae
  apply h hm a ha
  intro d hd
  exact (hmax d hd).trans (he.trans hae.symm).le

/-- Apply the stationary comparison to one actual deletion, and use the
sharp lower-dimensional result on its projected list. -/
theorem max_succ (hs : StationaryComparison) {h : ℕ} (hh : 2 ≤ h)
    (ih : SharpAt h) (hm : m+1 ≤ (h+1)+6) {a : Fin (m+1) → Vec (h+1)}
    (ha : Submodule.span ℝ (range a) = ⊤) (hmax : Maximizes a) :
    Parallelepiped (zonotope a) := by
  obtain ⟨i, hi, hv⟩ := small_deletion (by omega) hm ha
  obtain ⟨b, e, hb, he, hi'⟩ := unit hi
  obtain ⟨B, p⟩ := projection he
  have hBi : B.mulVecLin (a i) = 0 := by
    rw [hi', map_smul, Matrix.mulVecLin_apply, p.1, smul_zero]
  obtain ⟨d, hd, hq⟩ := quotient ha i p hBi
  have hlow : iso (B.mulVec '' zonotope a) ≤ 1 ∧
      (iso (B.mulVec '' zonotope a) = 1 ↔ Parallelepiped (B.mulVec '' zonotope a)) := by
    rw [hq]
    exact ih (by omega) d hd
  let V := zonotope (a ∘ i.succAbove)
  have hk : zonotope a = addSegment V e b := by rw [split a i, hi', scale _ _ hb]
  have hv' : volume.real V ≤ 6 / ((h : ℝ) + 7) * volume.real (addSegment V e b) := by
    rw [erase, Nat.cast_add, Nat.cast_one, show (h : ℝ) + 1 + 6 = h + 7 by ring, hk] at hv
    exact hv
  have comp := hs hh V e b (compact _) (convex _) (symm _) he hb
    (hk ▸ full ha) (stationary ha hmax hi' hb) hv' B p
  dsimp only at comp
  rw [← hk] at comp
  have htop := max_ge_one ha hmax
  have hp : Prism (zonotope a) e := by
    by_contra h
    exact (comp.2 h).not_ge (hlow.1.trans htop)
  have hbase : iso (B.mulVec '' zonotope a) = 1 :=
    le_antisymm hlow.1 (htop.trans (comp.1 hp).le)
  exact prism_lift p hp (hlow.2.mp hbase)

theorem sharp_succ (hs : StationaryComparison) {h : ℕ} (hh : 2 ≤ h)
    (ih : SharpAt h) : SharpAt (h+1) := by
  apply of_maxima
  intro m hm a ha hmax
  cases m with
  | zero => have := card_le ha; omega
  | succ m => exact max_succ hs hh ih hm ha hmax

end Zono

open Zono

/-- Theorem 1.1 from the stationary comparison and the planar maximality argument. -/
theorem sharpZonotope_of_stationaryComparison (hs : StationaryComparison)
    (plane : ∀ {m : ℕ} (a : Fin m → Vec 2), Submodule.span ℝ (range a) = ⊤ →
      Maximizes a → Parallelepiped (zonotope a)) :
    SharpZonotope := by
  have sharp (n : ℕ) (hn : 1 ≤ n) : SharpAt n := by
    induction n, hn using Nat.le_induction with
    | base =>
      apply of_maxima
      exact fun _ _ ha _ => dim_one ha
    | succ n hn ih =>
      rcases hn.eq_or_lt with rfl | h
      · exact of_maxima (fun _ a => plane a)
      · exact sharp_succ hs h ih
  intro n m hn
  exact sharp n hn (m := m)

end Segments
