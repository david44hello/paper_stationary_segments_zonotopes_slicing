-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section

namespace Segments
namespace Packed

set_option autoImplicit false

open Finset MvPolynomial

/-! The mask has a single high bit in every digit.
Only `passes` needs to be reduced to check the signs at a concrete integer value.
All sums over digit positions occur in the proof. -/

/-- The high bit of each of the first `N` base-`2^bits` digits. -/
def padding (bits N : ℕ) : ℕ :=
  let B := 2 ^ bits
  B / 2 * ((B ^ N - 1) / (B - 1))

/-- Arithmetic certificate for a signed integer evaluation. -/
abbrev passes (bits N : ℕ) (v : ℤ) : Prop :=
  ((v + (padding bits N : ℤ)).toNat &&& padding bits N) = padding bits N

/-- Read bit `r` of digit `j`. The bound on each digit prevents carries. -/
private theorem testBit_sum {bits r N j : ℕ} (d : ℕ → ℕ) (hd : ∀ i, d i < 2 ^ bits)
    (hr : r < bits) (hj : j < N) :
    (∑ i ∈ range N, (2 ^ bits) ^ i * d i).testBit (r + bits * j) = (d j).testBit r := by
  induction N generalizing d j with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ' (2 ^ bits) _, mul_assoc, ← mul_sum, pow_zero, one_mul]
    rw [Nat.testBit_two_pow_mul_add _ (hd 0)]
    cases j with
    | zero => simp [hr]
    | succ j =>
      rw [Nat.mul_succ, ← Nat.add_assoc, ite_eq_right (by omega), Nat.add_sub_cancel]
      exact ih (fun i => d (i + 1)) (fun i => hd (i + 1)) (by omega)

private theorem padding_eq (b N : ℕ) :
    padding (b + 1) N = ∑ i ∈ range N, (2 ^ (b + 1)) ^ i * 2 ^ b := by
  have hB : 2 ≤ (2 : ℕ) ^ (b + 1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos b
    omega
  have hhalf : (2 : ℕ) ^ (b + 1) / 2 = 2 ^ b := by rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
  unfold padding
  dsimp only
  rw [hhalf, ← Nat.geomSum_eq hB, mul_comm, sum_mul]

/-- Testing the mask checks the sign of every digit after subtracting the bias. -/
private theorem highBit_of_and {b N : ℕ} (d : ℕ → ℕ) (hd : ∀ i, d i < 2 ^ (b + 1))
    (h : ((∑ i ∈ range N, (2 ^ (b + 1)) ^ i * d i) &&& padding (b + 1) N) =
      padding (b + 1) N) {j : ℕ} (hj : j < N) :
    2 ^ b ≤ d j := by
  have hlt : 2 ^ b < (2 : ℕ) ^ (b + 1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos b
    omega
  have bit := congrArg (fun a : ℕ => a.testBit (b + (b + 1) * j)) h
  rw [Nat.testBit_and, testBit_sum d hd (Nat.lt_succ_self b) hj, padding_eq,
    testBit_sum (fun _ => 2 ^ b) (fun _ => hlt) (Nat.lt_succ_self b) hj,
    Nat.testBit_two_pow_self, Bool.and_true] at bit
  exact Nat.ge_two_pow_of_testBit bit

/-- A signed base expansion whose digits have magnitude below half the base
has nonnegative digits whenever the padded evaluation passes the mask test. -/
private theorem digit_nonneg {b N : ℕ} (f : ℕ → ℤ)
    (hf : ∀ i, |f i| < (2 : ℤ) ^ (b + 1) / 2)
    (h : passes (b + 1) N (∑ i ∈ range N, f i * ((2 : ℤ) ^ (b + 1)) ^ i))
    {j : ℕ} (hj : j < N) :
    0 ≤ f j := by
  have half : (2 : ℤ) ^ (b + 1) / 2 = ((2 ^ b : ℕ) : ℤ) := by
    push_cast
    rw [pow_succ]
    omega
  simp only [half, abs_lt] at hf
  let d (i : ℕ) := (f i + ((2 ^ b : ℕ) : ℤ)).toNat
  have hcast (i : ℕ) : (d i : ℤ) = f i + ((2 ^ b : ℕ) : ℤ) := by
    apply Int.toNat_of_nonneg
    have := hf i
    omega
  have hd (i : ℕ) : d i < 2 ^ (b + 1) := by
    rw [pow_succ]
    have := hcast i
    have := hf i
    omega
  have hsum : (∑ i ∈ range N, f i * ((2 : ℤ) ^ (b + 1)) ^ i) + (padding (b + 1) N : ℤ) =
      ((∑ i ∈ range N, (2 ^ (b + 1)) ^ i * d i : ℕ) : ℤ) := by
    rw [padding_eq, Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hcast]
    ring
  rw [passes, hsum, Int.toNat_natCast] at h
  have := highBit_of_and d hd h hj
  have := hcast j
  omega

variable {σ : Type*} [Fintype σ]

/-- Kronecker code of a monomial with exponents `m` and weights `w`. -/
def code (w : σ → ℕ) (m : σ →₀ ℕ) : ℕ := ∑ i, m i * w i

/-- Evaluation at powers of one base collects the monomials by their codes. -/
theorem eval_powers (p : MvPolynomial σ ℤ) (w : σ → ℕ) (B : ℤ) :
    eval (fun i => B ^ w i) p = ∑ m ∈ p.support, p.coeff m * B ^ code w m := by
  rw [eval_eq']
  refine sum_congr rfl fun m _ => ?_
  rw [code, ← prod_pow_eq_pow_sum]
  congr 1
  exact prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm (w i)]

/-- The digit before adding the bias, zero at positions with no monomial. -/
private def byCode (p : MvPolynomial σ ℤ) (w : σ → ℕ) (j : ℕ) : ℤ :=
  ∑ m ∈ p.support with code w m = j, p.coeff m

private theorem byCode_eq (p : MvPolynomial σ ℤ) (w : σ → ℕ)
    (hinj : Set.InjOn (code w) ↑p.support) {m : σ →₀ ℕ} (hm : m ∈ p.support) :
    byCode p w (code w m) = p.coeff m := by
  refine sum_eq_single_of_mem m (mem_filter.mpr ⟨hm, rfl⟩) ?_
  intro n hn hne
  obtain ⟨hn, he⟩ := mem_filter.mp hn
  exact (hne (hinj hn hm he)).elim

private theorem byCode_lt (p : MvPolynomial σ ℤ) (w : σ → ℕ)
    (hinj : Set.InjOn (code w) ↑p.support) {bound : ℤ} (hpos : 0 < bound)
    (hbound : ∀ m ∈ p.support, |p.coeff m| < bound) (j : ℕ) :
    |byCode p w j| < bound := by
  by_cases hex : ∃ m ∈ p.support, code w m = j
  · obtain ⟨m, hm, rfl⟩ := hex
    rw [byCode_eq p w hinj hm]
    exact hbound m hm
  · have he : (p.support.filter fun m => code w m = j) = ∅ :=
      filter_eq_empty_iff.mpr fun m hm he => hex ⟨m, hm, he⟩
    simpa [byCode, he] using hpos

private theorem eval_byCode (p : MvPolynomial σ ℤ) (w : σ → ℕ) (B : ℤ) {N : ℕ}
    (hrange : ∀ m ∈ p.support, code w m < N) :
    eval (fun i => B ^ w i) p = ∑ j ∈ range N, byCode p w j * B ^ j := by
  have hm : ∀ m ∈ p.support, code w m ∈ range N := fun m h => mem_range.mpr (hrange m h)
  rw [eval_powers, ← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun j _ => ?_
  rw [byCode, sum_mul]
  exact sum_congr rfl fun m h => by rw [(mem_filter.mp h).2]

/-- If the support has distinct codes below `N`, the mask test certifies every
coefficient simultaneously. A strict half-base bound suffices. -/
theorem coeff_nonneg_of_and_half (p : MvPolynomial σ ℤ) (w : σ → ℕ) (bits N : ℕ)
    (hinj : Set.InjOn (code w) ↑p.support)
    (hrange : ∀ m ∈ p.support, code w m < N)
    (hbound : ∀ m ∈ p.support, |p.coeff m| < (2 : ℤ) ^ bits / 2)
    (hcheck : passes bits N (eval (fun i => ((2 : ℤ) ^ bits) ^ w i) p))
    (m : σ →₀ ℕ) : 0 ≤ p.coeff m := by
  by_cases hm : m ∈ p.support
  · have hpos := (abs_nonneg _).trans_lt (hbound m hm)
    cases bits with
    | zero => norm_num at hpos
    | succ b =>
      rw [eval_byCode p w _ hrange] at hcheck
      rw [← byCode_eq p w hinj hm]
      exact digit_nonneg (byCode p w) (byCode_lt p w hinj hpos hbound) hcheck (hrange m hm)
  · have hz : p.coeff m = 0 := by simpa only [mem_support_iff, not_ne_iff] using hm
    exact hz.ge

/-- Kronecker substitution with a quarter-base bound on the coefficients. -/
theorem coeff_nonneg_of_and (p : MvPolynomial σ ℤ) (w : σ → ℕ) (bits N : ℕ)
    (hinj : Set.InjOn (code w) ↑p.support)
    (hrange : ∀ m ∈ p.support, code w m < N)
    (hbound : ∀ m ∈ p.support, |p.coeff m| < (2 : ℤ) ^ bits / 4)
    (hcheck : passes bits N (eval (fun i => ((2 : ℤ) ^ bits) ^ w i) p))
    (m : σ →₀ ℕ) : 0 ≤ p.coeff m := by
  refine coeff_nonneg_of_and_half p w bits N hinj hrange ?_ hcheck m
  intro n hn
  have := hbound n hn
  have := abs_nonneg (p.coeff n)
  omega

/-- A coefficient test at one integer tuple proves nonnegativity everywhere
on the closed nonnegative real orthant. -/
theorem eval₂_nonneg_of_and (p : MvPolynomial σ ℤ) (w : σ → ℕ) (bits N : ℕ)
    (hinj : Set.InjOn (code w) ↑p.support)
    (hrange : ∀ m ∈ p.support, code w m < N)
    (hbound : ∀ m ∈ p.support, |p.coeff m| < (2 : ℤ) ^ bits / 4)
    (hcheck : passes bits N (eval (fun i => ((2 : ℤ) ^ bits) ^ w i) p))
    (x : σ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval₂ (Int.castRingHom ℝ) x p := by
  rw [eval₂_eq']
  refine sum_nonneg fun m _ => mul_nonneg ?_ (prod_nonneg fun i _ => pow_nonneg (hx i) _)
  change 0 ≤ (p.coeff m : ℝ)
  exact_mod_cast coeff_nonneg_of_and p w bits N hinj hrange hbound hcheck m

end Packed
end Segments
