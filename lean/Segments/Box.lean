-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.BoxCast
public import Segments.BoxBounds
public import Segments.Necessary
public import Segments.Hermite
public import Segments.Eigen

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false
namespace Box

-- Proof of the terminal determinant tests of Section 6.

open Real Traceless

variable {h : ℕ} {C : Mat h} {x y u L T : ℝ} {d : Data ℝ} {w : Rounds ℝ}

/-- Convenience adapter for callers using the original weighted body. -/
theorem q_bound {Q : Set (Vec h)} {R : Vec h → ℝ}
    (hh : 2 ≤ h) (hQ : Body Q) (hr : Measurable R)
    (hbd : ∃ c : ℝ, ∀ v ∈ Q, |R v| ≤ c) (hmean : avg Q R = 1)
    (hmom : ∀ i j : Fin h, avg Q (fun v => R v * (v i * v j)) =
      if i = j then (1 : ℝ) else 0)
    (hx : 0 ≤ x) (hvar : avg Q (fun v => (R v - 1)^2) = x^2) (i : Fin h) :
    |Spectral.q hQ.cov_posDef i| ≤ x * √(Data.fourth h) := by
  have hb := Eigen.q_bound hh hQ hr hbd hmean hmom i
  rw [hvar, Real.sqrt_sq hx] at hb
  exact hb

/-- Apply the proven Hermite majorant at a single node b. The two logarithm
truncations at the negative node are directed differently. -/
private theorem reject_hermite {b : ℝ} (hh : 2 ≤ h) (hd : d.h = h) (hc : C.PosDef)
    (p : d.Encloses x y u) (v : d.Rounded w)
    (hq : ∀ i, |Spectral.q hc i| ≤ x * √(Data.fourth h))
    (hdet : C.det ≤ 1/u) (hlo : 0 < d.xlo) (hr : 0 < w.r) (hr1 : w.r < 1)
    (hb₀ : 0 ≤ b) (hb : b ≤ Data.bmax w.r)
    (hm : ((C - 1) * (C - 1)).trace / x^2 ≤ d.Mplus)
    (hn : ((1 - C⁻¹) * (1 - C⁻¹)).trace / x^2 ≤ d.NzeroPlus w.sqrtMK)
    (hg : d.Gminus ≤ ((C - 1).trace - log C.det) / x^2)
    (hlog : -log u / x^2 ≤ d.yhi / d.xlo + d.tail)
    (pass : d.HermitePass w b) : False := by
  obtain ⟨hB₀, hD₀, hlt⟩ := pass
  have hx := hlo.trans_le p.xlo_le
  have hq' (i : Fin h) : |Spectral.q hc i| ≤ w.r := by
    apply (hq i).trans
    rw [← hd]
    exact (mul_le_mul_of_nonneg_right p.le_xhi (Real.sqrt_nonneg _)).trans v.r
  have ha := (Hermite.node_bounds hh hr).1
  obtain ⟨hA, hD⟩ := Hermite.coefficients_of_truncations (h := h) (b := b)
    (A := Data.A0 d.h w.r b) (D := Data.Cstar d.h w.r b) hr hr1 ha
    (by rw [hd]; exact le_rfl) (by rw [hd]; exact le_rfl)
  have hB : Data.B0 d.h w.r b =
      Hermite.F' b (-(w.r / h)) + 2 * (w.r / h) * Data.A0 d.h w.r b := by
    rw [hd]
    rfl
  have hcost := Hermite.deficit_le hc hh (sq_pos_of_pos hx) hr hr1 hq' rfl
    hb₀ hb hA hB hB₀ hD hdet hm hn
  apply hlt.not_ge
  refine (hg.trans hcost).trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hlog hB₀
  · exact div_le_div_of_nonneg_left hD₀ (sq_pos_of_pos hlo)
      (pow_le_pow_left₀ hlo.le p.xlo_le 2)

/-- Soundness for arbitrary real endpoints and upward bounds. The L identity
and the relation u = 1 - xy are fields of Traceless.Inputs. The conclusion
holds already for h ≥ 2, in particular for h = n - 1 with n ≥ 5. -/
theorem strict_of_test (hh : 2 ≤ h) (hd : d.h = h) (hc : C.PosDef)
    (a : Inputs C x y u d.β d.e L T d.η d.lam d.V) (p : d.Encloses x y u)
    (hT : T = 2 * (y - u * x)) (ht : 0 ≤ T) (hη : 0 ≤ d.η)
    (hq : ∀ i, |Spectral.q hc i| ≤ x * √(Data.fourth h))
    (v : d.Rounded w) (test : d.Test w) : 1 < u * C.det := by
  by_contra hns
  have hdet : C.det ≤ 1/u := (le_div_iff₀ a.hu).mpr (by rw [mul_comm]; exact le_of_not_gt hns)
  have nec := necessary_of_det_le hc a hdet
  have hd₀ : 0 < d.h := hd.symm ▸ a.hh
  obtain ⟨hl₀, hl, hl', htlo, hthi⟩ := Data.bound_LT p a.hβ a.he a.hL hT ht
  obtain ⟨hm, hs⟩ := Data.bound_scatter hd₀ hη a.hlam hl htlo hthi
  rw [hd] at hs
  rcases test with hbad | hbad | hbad | ⟨_, test⟩
  · exact hbad.not_ge (htlo.trans hthi)
  · exact hbad.not_ge (nec.M_nonneg.trans hm)
  · exact hbad.not_ge (nec.S_nonneg.trans hs)
  obtain ⟨hn, hnz⟩ := Data.bound_inverse p v hd₀ hl hm
  rcases test with hbad | ⟨hxy, test⟩
  · rw [hd] at hn
    exact hbad.not_ge (nec.N_nonneg.trans hn)
  have hg := Data.bound_G p a.hx a.hβ a.he hxy
  rcases test with pass | pass | ⟨hlo, hr, hr6, pass⟩
  · have hn₀ := nec.N_nonneg
    rw [← hd] at hn₀
    have hb := Data.bound_sufficient p v hd₀ hl₀ hl hl' hm hs nec.S_nonneg hn hn₀
    rw [hd] at hb
    exact pass.not_ge ((hg.trans nec.test_le).trans hb)
  · have hn₀ := nec.Nzero_nonneg
    rw [← hd] at hn₀
    have hb := Data.bound_invcost p v hm hnz hn₀
    rw [hd] at hb
    exact pass.not_ge ((hg.trans (nec.inverse_test hc a.hx)).trans hb)
  · rw [hd] at hnz
    have hlog := Data.bound_log p a.hu a.hu_eq hxy hlo
    have hr1 : w.r < 1 := by linarith only [hr6]
    have hmax : 0 ≤ Data.bmax w.r := by unfold Data.bmax; positivity
    have noPass := fun {b : ℝ} (hb₀ : 0 ≤ b) (hb : b ≤ Data.bmax w.r) =>
      reject_hermite hh hd hc p v hq hdet hlo hr hr1 hb₀ hb (nec.hM.trans hm)
        (nec.hNzero.trans hnz) ((hg.trans nec.G_le).trans nec.deficit_le) hlog
    exact pass.elim (noPass le_rfl hmax) (noPass hmax le_rfl)

/-- The rational interface for a leaf. All constants, guards, roots,
truncations and coefficient tests are evaluated by d.Accept. -/
theorem strict_of_accept {d : Data ℚ} (hh : 2 ≤ h) (hd : d.toReal.h = h) (hc : C.PosDef)
    (a : Inputs C x y u d.toReal.β d.toReal.e L T d.toReal.η d.toReal.lam d.toReal.V)
    (p : d.toReal.Encloses x y u) (hT : T = 2 * (y - u * x))
    (ht : 0 ≤ T) (hη : 0 ≤ d.toReal.η)
    (hq : ∀ i, |Spectral.q hc i| ≤ x * √(Data.fourth h))
    (test : d.Accept) : 1 < u * C.det :=
  strict_of_test hh hd hc a p hT ht hη hq (d.rounded (a.hx.le.trans p.le_xhi))
    ((d.cast_test d.rounds).mpr test)

end Box
end Segments
