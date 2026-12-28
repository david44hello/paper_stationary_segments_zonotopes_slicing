-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.SlideCaps

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set MeasureTheory Filter Topology
namespace Segments
namespace Slide


variable {m : ℕ}

/-- Replace a whole parallel class by weighted copies of one segment.
The weights are zero on the other generators, so the list length is unchanged. -/
theorem add_weighted (b : Fin m → Plane) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h₁ : ∑ i, w i = 1) (hd : ∀ i, w i ≠ 0 → b i = 0)
    (v : Plane) :
    zonotope (fun i => b i + w i • v) = addSegment (zonotope b) v 1 := by
  have sum_eq (c : Vec m) : ∑ i, c i • (b i + w i • v) =
      (∑ i, c i • b i) + (∑ i, c i * w i) • v := by
    simp only [smul_add, smul_smul, Finset.sum_add_distrib, Finset.sum_smul]
  ext z
  constructor
  · rintro ⟨c,hc,rfl⟩
    refine ⟨_, ⟨c,hc,rfl⟩, ∑ i, c i * w i, ?_, sum_eq c⟩
    apply abs_le.mp
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← h₁]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_of_nonneg (hw i)]
    exact mul_le_of_le_one_left (hw i) (abs_le.mpr (Zono.mem_cube.mp hc i))
  rintro ⟨_,⟨c,hc,rfl⟩,s,hs,rfl⟩
  let d := fun i => if w i = 0 then c i else s
  have hdc : d ∈ cube m := Zono.mem_cube.mpr fun i => by
    dsimp only [d]
    split
    · exact Zono.mem_cube.mp hc i
    · exact hs
  have hb : ∑ i, d i • b i = ∑ i, c i • b i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w i = 0
    · simp [d,hi]
    · simp [hd i hi]
  have hs' : ∑ i, d i * w i = s := by
    calc
      _ = ∑ i, s * w i := Finset.sum_congr rfl fun i _ => by
        by_cases hi : w i = 0 <;> simp [d,hi]
      _ = s := by rw [← Finset.mul_sum, h₁, mul_one]
  exact ⟨d, hdc, by dsimp only; rw [sum_eq, hb, hs']⟩

def upper (t : ℝ) : Plane := ![1, t+1]
def lower (t : ℝ) : Plane := ![1, t-1]

private theorem diamond_bound {u v : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1)
    (hv : v ∈ Icc (-1 : ℝ) 1) : |u + v| + |u - v| ≤ 2 := by
  rcases abs_choice (u + v) with h|h <;> rcases abs_choice (u-v) with h'|h' <;>
    rw [h,h'] <;> linarith [hu.1,hu.2,hv.1,hv.2]

theorem caps_eq_add (R : Set Plane) (t : ℝ) :
    caps R t = addSegment (addSegment R (upper t) 1) (lower t) 1 := by
  ext z
  constructor
  · rintro ⟨r,hr,h⟩
    let x := z 0 - r 0
    let y := z 1 - r 1 - t * x
    change |x| + |y| ≤ 2 at h
    have h₁ : (x + y)/2 ∈ Icc (-1 : ℝ) 1 := by
      constructor <;> linarith [le_abs_self x,neg_le_abs x,le_abs_self y,neg_le_abs y]
    have h₂ : (x - y)/2 ∈ Icc (-1 : ℝ) 1 := by
      constructor <;> linarith [le_abs_self x,neg_le_abs x,le_abs_self y,neg_le_abs y]
    refine ⟨_,⟨r,hr,_,h₁,rfl⟩,_,h₂,?_⟩
    ext i
    fin_cases i <;> simp [upper, lower, x, y, Matrix.vecHead, Matrix.vecTail] <;> ring
  rintro ⟨_,⟨r,hr,u,hu,rfl⟩,v,hv,rfl⟩
  refine ⟨r,hr,?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, upper, lower,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  rw [show r 0 + u + v - r 0 = u + v by ring,
    show r 1 + u * (t+1) + v * (t-1) - r 1 - t * (u+v) = u-v by ring]
  exact diamond_bound hu hv

private def diamondMap : Plane →ₗ[ℝ] Plane where
  toFun x := x 0 • upper 0 + x 1 • lower 0
  map_add' x y := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' c x := by simp [smul_add, smul_smul]

theorem caps_zero_para {b : Fin m → Plane} (hb : ∀ i, b i = 0) :
    Parallelepiped (caps (zonotope b) 0) := by
  have inj : Function.Injective diamondMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h₀ := congrFun hx 0
    have h₁ := congrFun hx 1
    simp [diamondMap, upper, lower] at h₀ h₁
    ext i
    fin_cases i <;> simp <;> linarith
  let A := LinearEquiv.ofBijective diamondMap ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  refine ⟨A, ?_⟩
  rw [caps_eq_add]
  ext z
  constructor
  · rintro ⟨_,⟨_,⟨c,_,rfl⟩,u,hu,rfl⟩,v,hv,rfl⟩
    refine ⟨![u,v], Zono.mem_cube.mpr ?_, ?_⟩
    · simpa [Fin.forall_fin_two] using And.intro hu hv
    · change u • upper 0 + v • lower 0 = _
      simp [hb]
  rintro ⟨x,hx,rfl⟩
  have hz : (0 : Plane) ∈ zonotope b := ⟨0, Zono.mem_cube.mpr (by simp), by simp⟩
  exact ⟨_,⟨_,hz,x 0,Zono.mem_cube.mp hx 0,rfl⟩,x 1,Zono.mem_cube.mp hx 1,
    by rw [zero_add]; rfl⟩

def pair (u v : ℝ) : Plane := ![u + v, u - v]

/-- Weight on the first axis of the cone of directions. -/
def weight (p q : Fin m → ℝ) (i : Fin m) := if q i = 0 then p i else 0

def rest (p q : Fin m → ℝ) (i : Fin m) : Plane :=
  if p i = 0 ∨ q i = 0 then 0 else pair (p i) (q i)

def slid (p q : Fin m → ℝ) (t : ℝ) (i : Fin m) : Plane :=
  rest p q i + weight p q i • upper t + weight q p i • lower t

theorem weight_nonneg {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (q : Fin m → ℝ)
    (i : Fin m) : 0 ≤ weight p q i := by
  unfold weight
  split
  · exact hp i
  · exact le_rfl

theorem slid_caps {p q : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp₁ : ∑ i, weight p q i = 1) (hq₁ : ∑ i, weight q p i = 1) (t : ℝ) :
    zonotope (slid p q t) = caps (zonotope (rest p q)) t := by
  have hd₁ : ∀ i, weight p q i ≠ 0 → rest p q i = 0 := by
    intro i hi
    by_cases h : q i = 0
    · simp [rest,h]
    · simp [weight,h] at hi
  have hd₂ : ∀ i, weight q p i ≠ 0 → rest p q i + weight p q i • upper t = 0 := by
    intro i hi
    by_cases h : p i = 0
    · simp [rest,weight,h]
    · simp [weight,h] at hi
  rw [caps_eq_add, ← add_weighted _ _ (weight_nonneg hp q) hp₁ hd₁,
    ← add_weighted _ _ (weight_nonneg hq p) hq₁ hd₂]
  rfl

theorem slid_zero (p q : Fin m → ℝ) : slid p q 0 = fun i => pair (p i) (q i) := by
  ext i j
  by_cases h : p i = 0 <;> by_cases h' : q i = 0 <;> fin_cases j <;>
    simp [slid, rest, weight, h, h', upper, lower, pair]

theorem rest_strict {p q : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (i : Fin m) : rest p q i = 0 ∨ |rest p q i 1| < rest p q i 0 := by
  by_cases h : p i = 0 ∨ q i = 0
  · left; simp [rest,h]
  right
  simp only [rest, h, ↓reduceIte, pair, Matrix.cons_val_one, Matrix.cons_val_zero]
  obtain ⟨h₁,h₂⟩ := not_or.mp h
  have hp' := lt_of_le_of_ne (hp i) (Ne.symm h₁)
  have hq' := lt_of_le_of_ne (hq i) (Ne.symm h₂)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Maximality for a list whose two extreme classes have total weight one. -/
theorem normalized_max {p q : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp₁ : ∑ i, weight p q i = 1) (hq₁ : ∑ i, weight q p i = 1)
    {K : Set Plane} (hK : K = zonotope (fun i => pair (p i) (q i)))
    (hi : (interior K).Nonempty)
    (hmax : ∀ d : Fin m → Plane, Submodule.span ℝ (range d) = ⊤ → iso (zonotope d) ≤ iso K) :
    Parallelepiped K := by
  rw [← slid_zero, slid_caps hp hq hp₁ hq₁] at hK
  subst K
  by_cases hz : ∀ i, rest p q i = 0
  · exact caps_zero_para hz
  obtain ⟨d,hd,hd'⟩ := caps_improve (rest_strict hp hq) (not_forall.mp hz)
    (fun t => ⟨_, slid_caps hp hq hp₁ hq₁ t⟩) hi
  exact False.elim (hd'.not_ge (hmax d hd))

end Slide
end Segments
