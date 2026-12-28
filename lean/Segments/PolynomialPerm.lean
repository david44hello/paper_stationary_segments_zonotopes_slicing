-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PolynomialDefs

@[expose] public section
noncomputable section

namespace Segments
namespace TentPoly

set_option autoImplicit false

open Equiv

variable {R : Type*} [CommRing R]

def rest {n : ℕ} (v : Fin (n+1) → Slot) (i : Fin (n+1)) (j : Fin n) : Slot :=
  v (swap 0 i j.succ)

theorem perm_step {n : ℕ} (v : Fin (n+1) → Slot) (f : Slot → (Fin n → Slot) → R) :
    (∑ σ : Perm (Fin (n+1)), f (v (σ 0)) (fun j => v (σ j.succ))) =
      ∑ i, ∑ τ : Perm (Fin n), f (v i) (rest v i ∘ τ) := by
  rw [← Equiv.sum_comp (Perm.decomposeFin (n := n)).symm, Fintype.sum_prod_type]
  simp only [Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ]
  rfl

theorem sum2_eq (f : Slot → Slot → R) (v : Fin 2 → Slot) :
    (∑ σ : Perm (Fin 2), f (v (σ 0)) (v (σ 1))) = sum2 f (v 0) (v 1) := by
  refine (perm_step v (fun a w => f a (w 0))).trans ?_
  rw [Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique]
  rfl

theorem sum3_eq (f : Slot → Slot → Slot → R) (v : Fin 3 → Slot) :
    (∑ σ : Perm (Fin 3), f (v (σ 0)) (v (σ 1)) (v (σ 2))) =
      sum3 f (v 0) (v 1) (v 2) := by
  refine (perm_step v (fun a w => f a (w 0) (w 1))).trans ?_
  simp only [Function.comp_apply, sum2_eq]
  rw [Fin.sum_univ_three]
  rfl

theorem sum4_eq (f : Slot → Slot → Slot → Slot → R) (v : Fin 4 → Slot) :
    (∑ σ : Perm (Fin 4), f (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3))) =
      sum4 f (v 0) (v 1) (v 2) (v 3) := by
  refine (perm_step v (fun a w => f a (w 0) (w 1) (w 2))).trans ?_
  simp only [Function.comp_apply, sum3_eq]
  rw [Fin.sum_univ_four]
  rfl

/-- The fixed addition tree enumerates exactly the five-slot permutations. -/
theorem sum5_eq (f : Slot → Slot → Slot → Slot → Slot → R) :
    sum5 f = ∑ σ : Perm (Fin 5), f (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) := by
  symm
  refine (perm_step (n := 4) id (fun a w => f a (w 0) (w 1) (w 2) (w 3))).trans ?_
  simp only [Function.comp_apply, sum4_eq, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero]
  simp only [sum5, ← add_assoc]
  rfl

theorem tab_eq {α : Type*} (f : Slot → α) (a : Slot) : tab f a = f a := by
  fin_cases a <;> rfl

theorem sort2_tab2 {f g : Slot → Slot → R}
    (h : ∀ a b, a < b → f a b = g a b) (hs : ∀ a b, g a b = g b a)
    {a b : Slot} (hab : a ≠ b) : sort2 (tab2 f) a b = g a b := by
  rcases lt_or_gt_of_ne hab with h' | h'
  · simp only [sort2, ite_eq_left h', tab2, tab_eq, h a b h']
  · simp only [sort2, ite_eq_right h'.not_gt, tab2, tab_eq, ite_eq_left h', h b a h', hs b a]

theorem insert3_tab3 {f g : Slot → Slot → Slot → R}
    (h : ∀ a b c, a < b → b < c → f a b c = g a b c)
    (h₁ : ∀ a b c, g a b c = g b a c) (h₂ : ∀ a b c, g a b c = g a c b)
    {a b c : Slot} (hab : a < b) (hac : a ≠ c) (hbc : b ≠ c) :
    insert3 (tab3 f) a b c = g a b c := by
  unfold insert3 tab3
  simp only [tab_eq]
  rcases lt_or_gt_of_ne hbc with h' | h'
  · rw [ite_eq_left h', ite_eq_left ⟨hab, h'⟩, h _ _ _ hab h']
  rw [ite_eq_right h'.not_gt]
  rcases lt_or_gt_of_ne hac with h'' | h''
  · rw [ite_eq_left h'', ite_eq_left ⟨h'', h'⟩, h _ _ _ h'' h', h₂]
  · rw [ite_eq_right h''.not_gt, ite_eq_left ⟨h'', hab⟩, h _ _ _ h'' hab, h₁, h₂]

theorem sort3_tab3 {f g : Slot → Slot → Slot → R}
    (h : ∀ a b c, a < b → b < c → f a b c = g a b c)
    (h₁ : ∀ a b c, g a b c = g b a c) (h₂ : ∀ a b c, g a b c = g a c b)
    {a b c : Slot} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    sort3 (tab3 f) a b c = g a b c := by
  rcases lt_or_gt_of_ne hab with h' | h'
  · rw [sort3, ite_eq_left h', insert3_tab3 h h₁ h₂ h' hac hbc]
  · rw [sort3, ite_eq_right h'.not_gt, insert3_tab3 h h₁ h₂ h' hbc hac, h₁]

end TentPoly
end Segments
