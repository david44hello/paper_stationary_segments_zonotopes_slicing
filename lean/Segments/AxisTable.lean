-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.AxisCombine
public import Segments.AxisRound

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false
namespace Axis

/-! The seventeen rows and the 2048 support brackets. The parameters are
specified by integers. No numerical values of the maxima are assumed. -/

structure Row where
  b : ℝ
  q : ℝ
  e₀ : ℝ
  β : ℝ
  hb : 0 < b
  hq : 0 < q
  he : 1/10 ≤ e₀
  hea : e₀ ≤ 3*q/4
  hβ : 0 ≤ β

def make (b q e β : ℕ) (ok : 0 < b ∧ 0 < q ∧ 1000 ≤ e ∧ 4*e ≤ 3*q := by decide) : Row where
  b := (b:ℝ)/10000
  q := (q:ℝ)/10000
  e₀ := (e:ℝ)/10000
  β := (103/100)*((β:ℝ)/10000)
  hb := by have := ok.1; positivity
  hq := by have := ok.2.1; positivity
  he := by
    have h : 1000 ≤ (e:ℝ) := by exact_mod_cast ok.2.2.1
    linarith
  hea := by
    have h : 4*(e:ℝ) ≤ 3*q := by exact_mod_cast ok.2.2.2
    linarith
  hβ := by positivity

/-- Read down the left block, then down the right block. -/
def rows : Fin 17 → Row :=
  ![make 2540 41621 15369 8860,
    make 2941 36515 13147 7162,
    make 3230 32498 10559 5301,
    make 3373 30813 9481 4566,
    make 3511 29320 8513 3929,
    make 3643 27998 7636 3374,
    make 3766 26834 6837 2887,
    make 3882 25806 6105 2459,
    make 4090 24094 4815 1752,
    make 2388 36571 6276 2580,
    make 2598 33603 4904 1816,
    make 2777 31703 4454 1583,
    make 2960 29991 4037 1374,
    make 3144 28451 3647 1187,
    make 2246 35860 1557 351,
    make 2525 32564 1156 226,
    make 2716 30680 1055 198]

abbrev Bracket := Fin 2048
def grid (i : ℕ) := (i:ℝ)/2048
def k (i : Bracket) := grid (i.val+1)
def lower (i : Bracket) := endpoint (grid i.val)
def upper (i : Bracket) := endpoint (k i)

theorem k_mem (i : Bracket) : k i ∈ unitI := by
  have h : (i.val:ℝ)+1 ≤ 2048 := by exact_mod_cast i.isLt
  unfold k grid
  push_cast
  exact ⟨by positivity, by linarith⟩

theorem lower_pos (i : Bracket) : 0 < lower i := endpoint_pos _

theorem bracket_exists {V : ℝ} (hV : V ∈ Icc (3:ℝ) 10) :
    ∃ i : Bracket, V ∈ Icc (lower i) (upper i) := by
  have h0 : endpoint (grid 0) ≤ V := by simpa [grid] using hV.1
  have h1 : V ≤ endpoint (grid 2048) := by
    rw [show grid 2048 = 1 by norm_num [grid],endpoint_one]
    exact hV.2
  suffices ∀ n : ℕ, n ≤ 2048 → V ≤ endpoint (grid n) → 0 < n →
      ∃ i : Bracket, V ∈ Icc (lower i) (upper i) from
    this 2048 le_rfl h1 (by decide)
  intro n
  induction n with
  | zero => intro _ _ hn; omega
  | succ n ih =>
    intro hn hu _
    rcases le_total (endpoint (grid n)) V with h | h
    · exact ⟨⟨n,hn⟩,h,hu⟩
    by_cases he : n = 0
    · subst n
      exact ⟨⟨0,hn⟩,h0,hu⟩
    exact ih (by omega) h (by omega)

def zStar : ℝ := 11/200
def ceil7 (x : ℝ) := (⌈10^7*x⌉ : ℝ)/10^7
def maxGrid (F : Bracket → ℝ) := Finset.univ.sup' Finset.univ_nonempty F
def maxUp (F : Bracket → ℝ) := ceil7 (maxGrid F)

theorem ceil7_ge (x : ℝ) : x ≤ ceil7 x := by
  rw [ceil7,le_div_iff₀ (by norm_num),mul_comm]
  exact Int.le_ceil _

theorem le_maxUp (F : Bracket → ℝ) (i : Bracket) : F i ≤ maxUp F :=
  (Finset.le_sup' F (Finset.mem_univ i)).trans (ceil7_ge _)

theorem maxUp_mono {F H : Bracket → ℝ} (h : ∀ i, F i ≤ H i) : maxUp F ≤ maxUp H := by
  have hle : maxGrid F ≤ maxGrid H :=
    Finset.sup'_le _ _ fun i hi => (h i).trans (Finset.le_sup' H hi)
  unfold maxUp ceil7
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr (Int.ceil_mono
    (mul_le_mul_of_nonneg_left hle (by positivity)))) (by positivity)

namespace Row
variable (u : Row) (i : Bracket)

def a := 3*u.q/4
def cut := lo (upper i) u.e₀
def e := upper i * u.cut i ^ 2
def ν := roundedNu (lower i) u.q
def tailT := roundedTail (lower i) u.a u.q
def τ := (u.β / u.ν i) / small₁ (k i) (u.cut i)
def C₀ := roundedCost (k i) u.a u.q (u.cut i) (u.τ i)
def line (z : ℝ) := G u.b u.q (u.ν i) (u.tailT i) (u.C₀ i) z
def rate := slope u.b (u.ν i) (u.tailT i)
def g₀ := maxUp (fun j => u.line j 0)
def gStar := maxUp (fun j => u.line j zStar)
def gPrime := maxUp u.rate

def value (z ρ : ℝ) := u.β*(ρ-d) +
  if z ≤ zStar then u.g₀ + (u.gStar-u.g₀)*z/zStar else u.gStar + u.gPrime*(z-zStar)

theorem a_pos : 0 < u.a := by unfold a; linarith [u.hq]
theorem a_lt : u.a < u.q := by unfold a; linarith [u.hq]
theorem cut_mem : u.cut i ∈ unitI := lo_mem _ _
theorem cut_pos : 0 < u.cut i :=
  lo_pos (endpoint_pos _) (endpoint_bounds (k_mem i)).2 u.he
theorem e_pos : 0 < u.e i :=
  mul_pos (endpoint_pos _) (pow_pos (u.cut_pos i) _)
theorem e_le : u.e i ≤ u.a :=
  (lo_le (endpoint_pos _) (show 0 ≤ u.e₀ by linarith [u.he])).trans u.hea
theorem nu_bounds : u.ν i ∈ Icc 1 (nu (lower i) u.q) :=
  roundedNu_bounds (lower_pos i) u.hq
theorem nu_pos : 0 < u.ν i := zero_lt_one.trans_le (u.nu_bounds i).1
theorem tail_le : u.tailT i ≤ tail (lower i) u.a u.q :=
  roundedTail_le (lower_pos i) u.a_pos u.a_lt
theorem rate_nn : 0 ≤ u.rate i :=
  div_nonneg (mul_nonneg (u.nu_pos i).le (sub_nonneg.mpr
    ((u.tail_le i).trans (tail_bounds _ u.a_lt).2))) (mul_nonneg (by norm_num) u.hb.le)
theorem small_pos : 0 < small₁ (k i) (u.cut i) := by
  rw [small₁,← I₁_small _ (u.cut_mem i)]
  exact I₁_pos (k_mem i) (u.cut_mem i) (u.cut_pos i)
theorem tau_nn : 0 ≤ u.τ i :=
  div_nonneg (div_nonneg u.hβ (u.nu_pos i).le) (u.small_pos i).le
theorem beta_eq : u.ν i * u.τ i * I₁ (k i) (u.e i) = u.β := by
  rw [e,upper,I₁_small _ (u.cut_mem i)]
  change u.ν i * ((u.β/u.ν i)/small₁ (k i) (u.cut i)) * small₁ (k i) (u.cut i) = _
  rw [mul_assoc,div_mul_cancel₀ _ (u.small_pos i).ne', mul_div_cancel₀ _ (u.nu_pos i).ne']

theorem line_shift (z w : ℝ) : u.line i z = u.line i w + u.rate i*(z-w) := by
  unfold line G rate
  ring

theorem g₀_le : u.g₀ ≤ u.gStar := by
  apply maxUp_mono
  intro j
  rw [u.line_shift j zStar 0]
  exact le_add_of_nonneg_right (mul_nonneg (u.rate_nn _) (by norm_num [zStar]))

theorem gPrime_nn : 0 ≤ u.gPrime :=
  (u.rate_nn 0).trans (le_maxUp _ _)

theorem test_le_line {Q : Set Space} {L : Space → ℝ} {ρ z T : ℝ} {p : Direction}
    (h : Moments Q L (ρ-d) z) (hp : Normal Q p T) (hi : T^2 ∈ Icc (lower i) (upper i)) :
    test Q L p ≤ u.β*(ρ-d)+u.line i z :=
  h.bracket hp (lower_pos i) hi.1 (k_mem i) hi.2 u.hb u.hq u.a_lt (u.e_le i)
    (u.nu_pos i).le (u.nu_bounds i).2 (u.tail_le i) (u.tau_nn i) (u.beta_eq i)
    (le_roundedCost _ _ u.a_pos u.a_lt (u.cut_mem i))

end Row

def r_axis (z ρ : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 17 => (rows i).value z ρ)

end Axis
end Segments
