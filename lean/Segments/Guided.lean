-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Subdivision

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace Subdivision

/-- A suggested pattern of splits. Only the choices to subdivide are recorded. -/
inductive Plan where
  | leaf
  | fork (left right : Plan)

/-- Every leaf is tested, and both children of a split are mandatory. -/
def confirm (pass dir : Rect → Bool) : ℕ → Rect → Plan → Bool
  | _, p, .leaf => pass p
  | 0, _, .fork _ _ => false
  | k+1, p, .fork u v =>
    let q := p.split (dir p)
    confirm pass dir k q.1 u && confirm pass dir k q.2 v

theorem accepted {pass dir : Rect → Bool} {k : ℕ} {p : Rect} (h : pass p = true) :
    tree pass dir k p = true := by
  cases k <;> simp [tree, h]

theorem combine {pass dir : Rect → Bool} {k : ℕ} {p : Rect}
    (hl : tree pass dir k (p.split (dir p)).1 = true)
    (hr : tree pass dir k (p.split (dir p)).2 = true) :
    tree pass dir (k+1) p = true := by
  rw [tree]
  split
  · rfl
  · exact Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

theorem tree_of_confirm {pass dir : Rect → Bool} {k : ℕ} {p : Rect} (s : Plan)
    (h : confirm pass dir k p s = true) : tree pass dir k p = true := by
  induction s generalizing k p with
  | leaf =>
    apply accepted
    simpa [confirm] using h
  | fork a b ha hb =>
    cases k with
    | zero => simp [confirm] at h
    | succ k =>
      rw [confirm] at h
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
      exact combine (ha hl) (hb hr)

theorem checked {h : ℕ} (s : Plan) (ht : confirm (primary h) direction 42 start s = true) :
    verified h = true :=
  tree_of_confirm s ht

end Subdivision
end Segments
