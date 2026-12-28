-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FourPlaneDefs
public import Segments.FourCorner
public import Segments.Forward

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false
namespace FourPlane

-- Soundness of the supporting plane test.

open Box.Data (K eta)

section SupportingPlane

/-- The exact quadratic remainder for the tangent at (c,m). -/
theorem g_sub_plane (W lam c m ℓ t : ℝ) :
    g W lam ℓ t - plane W lam c m ℓ t =
      (ℓ - c)^2 + (2 * (t - m) - (ℓ - c))^2 + 4 * eta 4 * (t - m)^2 +
        lam * ((ℓ - c) - 2 * (1 + eta 4) * (t - m))^2 := by
  unfold plane g dEll dT B₁
  ring

theorem plane_le_g (W c m ℓ t : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    plane W lam c m ℓ t ≤ g W lam ℓ t := by
  have hη : 0 ≤ eta (4 : ℝ) := High.η_nonneg (by norm_num : (0 : ℝ) ≤ 4)
  rw [← sub_nonneg, g_sub_plane]
  positivity

/-- At each convex combination, use the supporting plane based there. -/
theorem convexOn_g (W : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ => g W lam p.1 p.2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hplane (c m : ℝ) :
      plane W lam c m (a * x.1 + b * y.1) (a * x.2 + b * y.2) =
        a * plane W lam c m x.1 x.2 + b * plane W lam c m y.1 y.2 := by
    unfold plane
    linear_combination (dEll lam c m * c + dT lam c m * m - g W lam c m) * hab
  let c := a * x.1 + b * y.1
  let m := a * x.2 + b * y.2
  change g W lam c m ≤ a * g W lam x.1 x.2 + b * g W lam y.1 y.2
  calc
    _ = plane W lam c m c m := by simp only [plane, sub_self, mul_zero, add_zero]
    _ = a * plane W lam c m x.1 x.2 + b * plane W lam c m y.1 y.2 := hplane c m
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (plane_le_g _ _ _ _ _ hlam) ha)
      (mul_le_mul_of_nonneg_left (plane_le_g _ _ _ _ _ hlam) hb)

theorem dEll_center_nonneg (A s m : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ dEll lam (center lam A s m) m := by
  have hc : 2 * B₁ lam * m / (2 + lam) ≤ center lam A s m := le_max_right _ _
  unfold dEll
  linarith only [(div_le_iff₀ (by positivity : 0 < 2 + lam)).mp hc]

/-- Combining the plane restriction with (cond), where H₂ is tr(H²). -/
theorem G₀_le (m : ℝ) {W Wp lam A s ℓ H₂ t : ℝ}
    (hW : W ≤ Wp) (hlam : 0 ≤ lam) (hℓ : A + s * t ≤ ℓ)
    (hcond : H₂ + (2 * t - ℓ)^2 + 4 * High.η 4 * t^2 +
      lam * (ℓ - 2 * (1 + High.η 4) * t)^2 ≤ High.K 4 * W) :
    G₀ Wp lam A s (center lam A s m) m t ≤ ℓ^2 - H₂ := by
  let c := center lam A s m
  calc
    _ ≤ plane Wp lam c m ℓ t := by
      have h := mul_le_mul_of_nonneg_left (sub_le_sub hℓ (le_refl c))
        (dEll_center_nonneg A s m hlam)
      exact add_le_add (add_le_add le_rfl h) le_rfl
    _ ≤ g Wp lam ℓ t := plane_le_g _ _ _ _ _ hlam
    _ ≤ _ := by
      have hk : 0 ≤ K (4 : ℝ) := (High.K_pos (by norm_num : (0 : ℝ) ≤ 4)).le
      change H₂ + (2 * t - ℓ)^2 + 4 * eta 4 * t^2 +
        lam * (ℓ - 2 * (1 + eta 4) * t)^2 ≤ K 4 * W at hcond
      unfold g B₁
      linarith only [hcond, mul_le_mul_of_nonneg_left hW hk]

theorem L_affine (W lam A s c m γ t : ℝ) :
    L W lam A s c m γ t = L W lam A s c m γ 0 + beta lam s c m γ * t := by
  unfold L G₀ plane beta
  ring

end SupportingPlane

section Interpolation

/-- The greatest possible drop below the secant for coefficient -β. -/
theorem dip_bound (β : ℝ) {lo hi t : ℝ} (hlo : lo ≤ t) (hhi : t ≤ hi) :
    -β * ((t - lo) * (hi - t)) ≤ dip β lo hi := by
  calc
    _ ≤ max 0 (-β) * ((t - lo) * (hi - t)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi))
    _ ≤ max 0 (-β) * ((hi - lo)^2 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (2 * t - lo - hi)])
        (le_max_left _ _)
    _ = _ := by unfold dip; ring

/-- The strict tests at the endpoints force positivity throughout the closed
interval. The first case also covers a singleton interval. -/
theorem fourend_pos {z γ p β lo hi t : ℝ} (hlo : lo ≤ t) (hhi : t ≤ hi)
    (ha : dip β lo hi < fourend z γ (p + β * lo) lo)
    (hb : dip β lo hi < fourend z γ (p + β * hi) hi) :
    0 < fourend z γ (p + β * t) t := by
  rcases hlo.eq_or_lt with he | hl
  · rw [← he]
    exact lt_of_le_of_lt (by unfold dip; positivity) ha
  let f := fun x => fourend z γ (p + β * x) x
  change dip β lo hi < f lo at ha
  change dip β lo hi < f hi at hb
  change 0 < f t
  have hsec : (hi - t) * f lo + (t - lo) * f hi =
      (hi - lo) * (f t + -β * ((t - lo) * (hi - t))) := by
    unfold f fourend
    ring
  have hw := sub_pos.mpr (hl.trans_le hhi)
  have hcomb := add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr hhi))
    (mul_lt_mul_of_pos_left hb (sub_pos.mpr hl))
  apply lt_of_mul_lt_mul_left _ hw.le
  linarith only [hsec, hcomb, mul_le_mul_of_nonneg_left (dip_bound β hlo hhi) hw.le]

end Interpolation

/-- Multiply (fourtan) by 1 + z, substitute the two lower bounds via v,
and majorize both increasing terms in z. -/
theorem fourend_nonpos {z zp t u ℓ G v γ : ℝ} (ht : t ≤ 1)
    (hz : 0 ≤ z) (hzp : z ≤ zp) (hu : u * (1 + z) = 1 - t) (hγ : γ ≤ 1)
    (hv : v ≤ (6 - 4 * γ) * ℓ + (2 - γ) * G)
    (htan : u * (6 * (1 - γ) + (6 - 4 * γ) * ℓ + (2 - γ) * G) ≤
      6 * (1 - γ) + γ^2 / (1 + High.η 3) + High.K 3 * z) :
    fourend zp γ v t ≤ 0 := by
  have hk : 0 ≤ K (3 : ℝ) := (High.K_pos (by norm_num : (0 : ℝ) ≤ 3)).le
  have hη : 0 ≤ eta (3 : ℝ) := High.η_nonneg (by norm_num : (0 : ℝ) ≤ 3)
  have hz₁ : 0 ≤ 1 + z := by positivity
  have hzp₁ : 1 + z ≤ 1 + zp := add_le_add le_rfl hzp
  have hpen : (1 + z) * (γ^2 / (1 + eta 3) + K 3 * z) ≤
      (1 + zp) * (γ^2 / (1 + eta 3) + K 3 * zp) :=
    mul_le_mul hzp₁ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hzp hk))
      (by positivity) (hz₁.trans hzp₁)
  have hzterm := mul_le_mul_of_nonneg_left hzp (sub_nonneg.mpr hγ)
  change u * (6 * (1 - γ) + (6 - 4 * γ) * ℓ + (2 - γ) * G) ≤
    6 * (1 - γ) + γ^2 / (1 + eta 3) + K 3 * z at htan
  have h := mul_le_mul_of_nonneg_right htan hz₁
  rw [mul_right_comm u _ (1 + z), hu] at h
  unfold fourend
  linarith only [h, hpen, hzterm, mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ht)]

/-- Section 9 supporting plane contradiction for real data. The hypotheses
(cond) and (fourtan) use ℓ = tr H and H₂ = tr(H²). The proof allows t = 1
and needs no lower bound on W or sign conditions on A and s. -/
theorem false_of_planePass {Wp zp lo hi lam A s t z u ℓ H₂ W : ℝ}
    (hlo : lo ≤ t) (hhi : t ≤ hi) (ht : t ≤ 1)
    (hz : 0 ≤ z) (hzp : z ≤ zp) (hu : u * (1 + z) = 1 - t)
    (hℓ : A + s * t ≤ ℓ) (hlam : 0 ≤ lam) (hW : W ≤ Wp)
    (hcond : H₂ + (2 * t - ℓ)^2 + 4 * High.η 4 * t^2 +
      lam * (ℓ - 2 * (1 + High.η 4) * t)^2 ≤ High.K 4 * W)
    (htan : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 →
      u * (6 * (1 - γ) + (6 - 4 * γ) * ℓ + (2 - γ) * (ℓ^2 - H₂)) ≤
        6 * (1 - γ) + γ^2 / (1 + High.η 3) + High.K 3 * z)
    (hpass : planePass Wp zp lo hi lam A s) : False := by
  let m := (lo + hi) / 2
  let c := center lam A s m
  let γ := gamma Wp zp lam A s c m
  have hγ₀ : 0 ≤ γ := le_max_left _ _
  have hγ : γ ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hv : L Wp lam A s c m γ t ≤ (6 - 4 * γ) * ℓ + (2 - γ) * (ℓ^2 - H₂) :=
    add_le_add (mul_le_mul_of_nonneg_left hℓ (by linarith only [hγ]))
      (mul_le_mul_of_nonneg_left (G₀_le m hW hlam hℓ hcond) (by linarith only [hγ]))
  have hn := fourend_nonpos ht hz hzp hu hγ hv (htan γ hγ₀ hγ)
  have ha : dip (beta lam s c m γ) lo hi < fourend zp γ (L Wp lam A s c m γ lo) lo :=
    hpass.1
  have hb : dip (beta lam s c m γ) lo hi < fourend zp γ (L Wp lam A s c m γ hi) hi :=
    hpass.2
  rw [L_affine] at ha hb hn
  exact (not_lt_of_ge hn) (fourend_pos hlo hhi ha hb)

/-- Rational certificate with real underlying data. All seven computed
parameters are transferred exactly by `planePass_cast`. -/
theorem false_of_planePass_rat {Wp zp lo hi lam A s : ℚ} {t z u ℓ H₂ W : ℝ}
    (hlo : (lo : ℝ) ≤ t) (hhi : t ≤ hi) (ht : t ≤ 1)
    (hz : 0 ≤ z) (hzp : z ≤ zp) (hu : u * (1 + z) = 1 - t)
    (hℓ : (A : ℝ) + s * t ≤ ℓ) (hlam : 0 ≤ lam) (hW : W ≤ Wp)
    (hcond : H₂ + (2 * t - ℓ)^2 + 4 * High.η 4 * t^2 +
      lam * (ℓ - 2 * (1 + High.η 4) * t)^2 ≤ High.K 4 * W)
    (htan : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 →
      u * (6 * (1 - γ) + (6 - 4 * γ) * ℓ + (2 - γ) * (ℓ^2 - H₂)) ≤
        6 * (1 - γ) + γ^2 / (1 + High.η 3) + High.K 3 * z)
    (hpass : planePass Wp zp lo hi lam A s) : False :=
  false_of_planePass hlo hhi ht hz hzp hu hℓ (by exact_mod_cast hlam) hW hcond htan
    ((planePass_cast Wp zp lo hi lam A s).mpr hpass)

/-- Matrix form. The conditional trace estimate is the scalar output of
`Chord.Forward.conditional_trace` in dimension four. The reverse estimate and
determinant inequality give the entire family (fourtan) by `Four.tangent`. -/
theorem false_of_planePass_matrix {C : Mat 3} {Wp zp lo hi lam A s t z u W : ℝ}
    (hc : C.PosDef) (hu₀ : 0 < u) (hdet : u * C.det ≤ 1)
    (hrev : ((1 - C⁻¹) * (1 - C⁻¹)).trace + High.η 3 * Four.j C ^ 2 ≤ High.K 3 * z)
    (hlo : lo ≤ t) (hhi : t ≤ hi) (hz : 0 ≤ z) (hzp : z ≤ zp)
    (hu : u * (1 + z) = 1 - t) (hℓ : A + s * t ≤ (C - 1).trace)
    (hlam : 0 ≤ lam) (hW : W ≤ Wp)
    (hcond : ((C - 1) * (C - 1)).trace + (2 * t - (C - 1).trace)^2 +
      4 * High.η 4 * t^2 + lam * ((C - 1).trace - 2 * (1 + High.η 4) * t)^2 ≤ High.K 4 * W)
    (hpass : planePass Wp zp lo hi lam A s) : False := by
  have ht : t ≤ 1 := by
    rw [← sub_nonneg, ← hu]
    positivity
  exact false_of_planePass hlo hhi ht hz hzp hu hℓ hlam hW hcond
    (fun _ _ hγ => Four.tangent hc hu₀ hdet hrev hz hγ) hpass

end FourPlane
end Segments
