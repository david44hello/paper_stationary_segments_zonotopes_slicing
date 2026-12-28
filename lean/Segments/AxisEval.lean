-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.AxisFraction

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false
namespace Axis

namespace Calc

/-! Agreement of the rational arithmetic with the real construction. -/

structure Matches (f : Input) (u : Row) : Prop where
  b : val f.b = u.b
  q : val f.q = u.q
  e : val f.e = u.e₀
  beta : val f.beta = u.β

theorem raw_match (b q e β : ℕ) (ok : 0 < b ∧ 0 < q ∧ 1000 ≤ e ∧ 4*e ≤ 3*q) :
    Matches (raw b q e β) (make b q e β ok) := by
  constructor <;> simp [raw,make]

theorem tab_match (j : Fin 17) : Matches (tab j) (rows j) := by
  fin_cases j <;> apply raw_match <;> decide

variable (w k p : F)

@[simp] theorem val_mass : val (massQ k) = mass (val k) := by simp [massQ,mass]
@[simp] theorem val_end : val (endpointQ k) = endpoint (val k) := by
  simp [endpointQ,endpoint,second]
@[simp] theorem val_down : val (downQ w) = down (val w) := by simp [downQ,down]
@[simp] theorem val_hi : val (hiQ w p) = hi (val w) (val p) := by simp [hiQ,hi,up]
@[simp] theorem val_lo : val (loQ w p) = lo (val w) (val p) := by simp [loQ,lo]
@[simp] theorem val_tail : val (tailQ w p) = capTail (val w) (val p) := by simp [tailQ,capTail]
@[simp] theorem val_small1 : val (small1Q k w) = small₁ (val k) (val w) := by
  simp [small1Q,small₁]
@[simp] theorem val_small2 : val (small2Q k w) = small₂ (val k) (val w) := by
  simp [small2Q,small₂]
@[simp] theorem val_upper1 : val (upper1Q k p) = upper₁ (val k) (val p) := by
  simp [upper1Q,upper₁,le_iff_val,apply_ite val]
@[simp] theorem val_upper2 : val (upper2Q k p) = upper₂ (val k) (val p) := by
  simp [upper2Q,upper₂,le_iff_val,apply_ite val]

set_option maxHeartbeats 1200000 in
theorem atGrid_val {f : Input} {u : Row} (h : Matches f u) (i : Bracket) :
    atGrid f i.val =
      ⟨⌈10^7*u.line i 0⌉,⌈10^7*u.line i zStar⌉,⌈10^7*u.rate i⌉⟩ := by
  rw [u.line_shift i zStar 0, sub_zero]
  simp [atGrid,h.b,h.q,h.beta,h.e,Row.line,Row.rate,G,slope,D,zStar,Row.ν,roundedNu,capFactor,
    Row.a,Row.τ,Row.tailT,roundedTail,Row.C₀,roundedCost,Row.cut,lower,upper,Axis.k,grid]

def proj (a : Triple) (j : Fin 3) := (![a.zero,a.star,a.slope] : Fin 3 → ℤ) j

theorem proj_merge (a b : Triple) (j : Fin 3) : proj (merge a b) j = max (proj a j) (proj b j) := by
  fin_cases j <;> rfl

theorem block_upper (u : Input) (j : Fin 3) (n i : ℕ) (s : ℤ) :
    proj (block u i n) j ≤ s ↔ ∀ m, i ≤ m → m < i+2^n → proj (atGrid u m) j ≤ s := by
  induction n generalizing i with
  | zero =>
    rw [block,pow_zero]
    exact ⟨fun h m hlo hhi => by rwa [show m = i by omega],fun h => h i le_rfl (by omega)⟩
  | succ n ih =>
    rw [block,proj_merge,max_le_iff,ih,ih,pow_succ]
    constructor
    · rintro ⟨h₁,h₂⟩ m hm hm'
      by_cases h : m < i+2^n
      · exact h₁ _ hm h
      exact h₂ _ (by omega) (by omega)
    intro h
    exact ⟨fun m hm hm' => h _ hm (by omega),fun m hm hm' => h _ (by omega) (by omega)⟩

theorem block_max (f : Input) (j : Fin 3) (F : Bracket → ℝ)
    (h : ∀ i : Bracket, proj (atGrid f i.val) j = ⌈10^7*F i⌉) :
    proj (block f 0 11) j = ⌈10^7*maxGrid F⌉ := by
  apply eq_of_forall_ge_iff
  intro s
  rw [block_upper,Int.ceil_le,← le_div_iff₀' (by norm_num : (0:ℝ) < 10^7),
    maxGrid,Finset.sup'_le_iff]
  constructor
  · intro hh i _
    rw [le_div_iff₀' (by norm_num : (0:ℝ) < 10^7),← Int.ceil_le,← h]
    exact hh i.val (Nat.zero_le _) i.isLt
  intro hh m _ hm
  let i : Bracket := ⟨m,hm⟩
  change proj (atGrid f i.val) _ ≤ _
  rw [h,Int.ceil_le,← le_div_iff₀' (by norm_num : (0:ℝ) < 10^7)]
  exact hh i (Finset.mem_univ _)

theorem grid_values (j : Fin 17) (h : block (tab j) 0 11 = values j) :
    (rows j).g₀ = ((values j).zero:ℝ)/10^7 ∧
    (rows j).gStar = ((values j).star:ℝ)/10^7 ∧
    (rows j).gPrime = ((values j).slope:ℝ)/10^7 := by
  have h₀ := block_max (tab j) 0 (fun i => (rows j).line i 0)
    (fun i => by rw [atGrid_val (tab_match j)]; rfl)
  have h₁ := block_max (tab j) 1 (fun i => (rows j).line i zStar)
    (fun i => by rw [atGrid_val (tab_match j)]; rfl)
  have h₂ := block_max (tab j) 2 (rows j).rate
    (fun i => by rw [atGrid_val (tab_match j)]; rfl)
  rw [h] at h₀ h₁ h₂
  unfold Row.g₀ Row.gStar Row.gPrime maxUp ceil7
  rw [← h₀,← h₁,← h₂]
  exact ⟨rfl,rfl,rfl⟩

end Calc
end Axis
end Segments
