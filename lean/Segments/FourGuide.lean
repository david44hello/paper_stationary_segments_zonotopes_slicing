-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Four
public import Segments.Guided
public import Segments.FastDirect

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

set_option autoImplicit false

namespace Four
open Subdivision


inductive Inner where
  | test (index : ℕ)
  | fork (left right : Inner)

/-- A split suggestion has no authority over the tests at its leaves. -/
inductive Guide where
  | primary
  | whole (index : ℕ)
  | split (upper : ℕ) (lower : Inner)
  | fork (left right : Guide)

def follow (check : ℚ → ℚ → ℕ → Bool) : ℕ → ℚ → ℚ → Inner → Bool
  | _, l, h, .test k => check l h k
  | 0, _, _, .fork _ _ => false
  | n+1, l, h, .fork left right =>
    let m := (l+h)/2
    follow check n l m left && follow check n m h right

theorem bisect_of_follow {check : ℚ → ℚ → ℕ → Bool} {test : ℚ → ℚ → Bool}
    (sound : ∀ a b k, check a b k = true → test a b = true)
    {n : ℕ} {l h : ℚ} {g : Inner}
    (hs : follow check n l h g = true) : bisect test n l h = true := by
  induction g generalizing n l h with
  | test k =>
    have hh : test l h = true := sound l h k (by simpa only [follow] using hs)
    cases n <;> simp [bisect,hh]
  | fork left right ih₁ ih₂ =>
    cases n with
    | zero => simp [follow] at hs
    | succ n =>
      rw [follow] at hs
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hs
      rw [bisect]
      split
      · rfl
      · exact Bool.and_eq_true_iff.mpr ⟨ih₁ h₁,ih₂ h₂⟩

def eligible (p : Rect) : Bool := decide (p.b-p.a ≤ 1/32 ∧ p.m-p.l ≤ 1/8) && decide (tu p < 1)

def replay (initial gate : Rect → Bool) (lower : Rect → ℚ)
    (check : Rect → ℚ → ℚ → ℕ → Bool) : ℕ → Rect → Guide → Bool
  | _, p, .primary => initial p
  | _, p, .whole k => gate p && check p (lower p) (14/5) k
  | _, p, .split k g =>
      gate p && decide (lower p < 139/100) && check p (139/100) (14/5) k &&
        follow (check p) 14 (lower p) (139/100) g
  | 0, _, .fork _ _ => false
  | n+1, p, .fork left right =>
      replay initial gate lower check n (L p) left && replay initial gate lower check n (R p) right

theorem replay_sound {initial gate pass₀ : Rect → Bool} {lower : Rect → ℚ}
    {check : Rect → ℚ → ℚ → ℕ → Bool} {test : Rect → ℚ → ℚ → Bool}
    (h₁ : ∀ p, initial p = true → pass₀ p = true)
    (h₂ : ∀ p, gate p = true → peaks (test p) (lower p) = true → pass₀ p = true)
    (h₃ : ∀ p a b k, check p a b k = true → test p a b = true)
    {n : ℕ} {p : Rect} (s : Guide)
    (hs : replay initial gate lower check n p s = true) :
    tree pass₀ direction n p = true := by
  induction s generalizing n p with
  | primary =>
    rw [replay] at hs
    exact accepted (h₁ p hs)
  | whole k =>
    rw [replay] at hs
    obtain ⟨hg,ht⟩ := Bool.and_eq_true_iff.mp hs
    exact accepted (h₂ p hg (Bool.or_eq_true_iff.mpr (Or.inl (h₃ p _ _ k ht))))
  | split k g =>
    simp only [replay,Bool.and_eq_true] at hs
    obtain ⟨⟨⟨hg,hc⟩,ht⟩,hl⟩ := hs
    apply accepted
    apply h₂ p hg
    unfold peaks
    simp only [Bool.or_eq_true,Bool.and_eq_true]
    exact Or.inr ⟨⟨hc,h₃ p _ _ k ht⟩,bisect_of_follow (h₃ p) hl⟩
  | fork left right ih₁ ih₂ =>
    cases n with
    | zero => simp [replay] at hs
    | succ n =>
      rw [replay] at hs
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hs
      exact combine (ih₁ hl) (ih₂ hr)

theorem pass_of_peak {p : Rect} (h : eligible p = true)
    (hpeak : peaks (peakTest p) (pl p) = true) : pass p = true := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  unfold pass
  exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr
    ⟨h₁,Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨h₂,hpeak⟩))⟩))


theorem pass_of_primary (p : Rect) (hp : Fast.basic p = true) : pass p = true := by
  unfold pass
  exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true ((Fast.basic_iff p).mp hp)))

end Four
end Segments
