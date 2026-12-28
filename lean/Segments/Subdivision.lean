-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.CapInterval
public import Segments.Quadrature

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace Subdivision

structure Rect where
  a : ℚ
  b : ℚ
  l : ℚ
  m : ℚ
deriving Repr

namespace Rect
def Inside (p : Rect) (c y : ℝ) : Prop :=
  c ∈ Icc (p.a : ℝ) p.b ∧ y ∈ Icc (p.l : ℝ) p.m

def Range (p : Rect) : Prop := 0 ≤ p.a ∧ p.b ≤ 1 ∧ 0 ≤ p.l ∧ p.m ≤ 12

def split (p : Rect) (dir : Bool) : Rect × Rect :=
  if dir then
    let t := (p.a+p.b)/2
    (⟨p.a,t,p.l,p.m⟩,⟨t,p.b,p.l,p.m⟩)
  else
    let t := (p.l+p.m)/2
    (⟨p.a,p.b,p.l,t⟩,⟨p.a,p.b,t,p.m⟩)

theorem cover {p : Rect} {c y : ℝ} (hi : p.Inside c y) (hr : p.Range) (dir : Bool) :
    let q := p.split dir
    (q.1.Inside c y ∧ q.1.Range) ∨ (q.2.Inside c y ∧ q.2.Range) := by
  obtain ⟨⟨ha,hb⟩,⟨hl,hm⟩⟩ := hi
  have hab : p.a ≤ p.b := by exact_mod_cast ha.trans hb
  have hlm : p.l ≤ p.m := by exact_mod_cast hl.trans hm
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hr
  cases dir
  · let t := (p.l+p.m)/2
    rcases le_total y (t : ℝ) with h | h
    · exact Or.inl ⟨⟨⟨ha,hb⟩,⟨hl,h⟩⟩,h₁,h₂,h₃,show t ≤ 12 by unfold t; linarith⟩
    · exact Or.inr ⟨⟨⟨ha,hb⟩,⟨h,hm⟩⟩,h₁,h₂,show 0 ≤ t by unfold t; linarith,h₄⟩
  · let t := (p.a+p.b)/2
    rcases le_total c (t : ℝ) with h | h
    · exact Or.inl ⟨⟨⟨ha,h⟩,⟨hl,hm⟩⟩,h₁,show t ≤ 1 by unfold t; linarith,h₃,h₄⟩
    · exact Or.inr ⟨⟨⟨h,hb⟩,⟨hl,hm⟩⟩,show 0 ≤ t by unfold t; linarith,h₂,h₃,h₄⟩

end Rect

/-- Test the parent first. If it fails, both closed children must pass. -/
def tree (pass dir : Rect → Bool) : ℕ → Rect → Bool
  | 0, p => pass p
  | k+1, p => if pass p then true else
      let q := p.split (dir p)
      tree pass dir k q.1 && tree pass dir k q.2

theorem exists_leaf {pass dir : Rect → Bool} {c y : ℝ} {k : ℕ} {p : Rect}
    (h : tree pass dir k p = true) (hi : p.Inside c y) (hr : p.Range) :
    ∃ q : Rect, q.Inside c y ∧ q.Range ∧ pass q = true := by
  induction k generalizing p with
  | zero => exact ⟨p,hi,hr,h⟩
  | succ k ih =>
    rw [tree] at h
    split at h
    · exact ⟨p,hi,hr,by assumption⟩
    · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      rcases Rect.cover hi hr (dir p) with h | h
      · exact ih h₁ h.1 h.2
      · exact ih h₂ h.1 h.2

def start : Rect := ⟨0,1,0,12⟩

def direction (p : Rect) : Bool := decide (p.m-p.l ≤ 2*(p.b-p.a))

def primary (h : ℕ) (p : Rect) : Bool :=
  let e := Primary.Ends.make h p.a p.b
  let b := e.convert (h:ℚ) (Pair.Iq (h+1))
  decide (b.pass p.l p.m)

/-- The argument is the dimension of the base, one less than that of the body. -/
def verified (h : ℕ) : Bool := tree (primary h) direction 42 start

theorem covered {pass dir : Rect → Bool} {k : ℕ} (hv : tree pass dir k start = true)
    {c y : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 12) :
    ∃ p : Rect, p.Inside c y ∧ p.Range ∧ pass p = true := by
  exact exists_leaf hv (by simpa [Rect.Inside,start] using And.intro hc hy)
    (by norm_num [Rect.Range,start])

end Subdivision
end Segments
