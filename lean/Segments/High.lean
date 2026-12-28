-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section

namespace Segments
namespace High

/-! Section 4. All parameters, including the dimension, are real.
The two estimates meet at 549/200 = 2.745. -/

open Real

/-- The chord deficit bound. -/
def D (n : ℝ) : ℝ := 6 / (n + 6)

def q (n : ℝ) : ℝ := (n + 1) * (n + 2) / ((n + 3) * (n + 4))
def K (n : ℝ) : ℝ := 549 / 100 * q n
def μ (n : ℝ) : ℝ := 1 - q n
def η (n : ℝ) : ℝ := μ n / (K n - n * μ n)

/-- The rational term in the lower bound on the log determinant comparison. -/
def A (z w : ℝ) : ℝ := 3 * (2 * z + w) / (1 + 3 * z + w)

section Dimension

variable {n : ℝ}

theorem D_bounds (hn : 60 ≤ n) : 0 < D n ∧ D n ≤ 91 / 1000 := by
  have hn' : 0 < n := by linarith
  unfold D
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem q_le (hn : 0 ≤ n) : q n ≤ 1 - 2 * D n / 3 := by
  unfold q D
  field_simp
  linarith

theorem K_pos (hn : 0 ≤ n) : 0 < K n := by
  unfold K q
  positivity

theorem K_prev_le (hn : 1 ≤ n) : K (n - 1) ≤ K n := by
  unfold K q
  have h : 0 ≤ n - 1 := by linarith
  have h' : 0 ≤ n := by linarith
  field_simp
  nlinarith [sq_nonneg n]

/-- The denominator in the definition of η, with its bound from §2. -/
theorem K_sub_bounds (hn : 0 ≤ n) : 0 < K n - n * μ n ∧ K n - n * μ n ≤ 3 / 2 := by
  unfold K μ q
  constructor <;> field_simp <;> nlinarith [sq_nonneg n]

theorem η_nonneg (hn : 0 ≤ n) : 0 ≤ η n := by
  have hD : 0 < D n := by unfold D; positivity
  have hμ : 0 ≤ μ n := by unfold μ; linarith [q_le hn]
  exact div_nonneg hμ (K_sub_bounds hn).1.le

theorem z_le_sq {z : ℝ} (hn : 60 ≤ n)
    (hv : z / D n ^ 2 ≤ (n - 1) / (n - 1 + 2)) : z ≤ D n ^ 2 := by
  have hd := (D_bounds hn).1
  have h : (n - 1) / (n - 1 + 2) ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact (div_le_one (by positivity)).mp (hv.trans h)

end Dimension

section Logarithms

/-- The endpoint estimate at s = 0.46, using the quadratic lower bound on exp. -/
theorem log_endpoint : -log (54 / 100) < (9 / 5 : ℝ) * (46 / 100) := by
  rw [← log_inv, log_lt_iff_lt_exp (by norm_num)]
  apply lt_of_lt_of_le _ (quadratic_le_exp_of_nonneg (by norm_num))
  norm_num

/-- Concavity of log along the segment from 1 to 0.54. -/
theorem linear_log_nonneg {s b : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 46 / 100)
    (hb : 9 / 5 ≤ b) : 0 ≤ b * s + log (1 - s) := by
  have ha : 0 ≤ s / (46 / 100) := by positivity
  have hc : 0 ≤ 1 - s / (46 / 100) := by linarith
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (54 / 100 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) ha hc (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, log_one,
      show s / (46 / 100) * (54 / 100) + (1 - s / (46 / 100)) * 1 = 1 - s by ring] at h
  linarith only [h, mul_le_mul_of_nonneg_left log_endpoint.le ha,
    mul_le_mul_of_nonneg_right hb hs]

/-- A quadratic correction to the tangent bound for log on [1,∞). -/
theorem log_one_add_upper {x : ℝ} (hx : 0 ≤ x) :
    log (1 + x) ≤ x - x ^ 2 / (2 * (1 + x)) := by
  have hp : 0 < 1 + x := by positivity
  calc
    _ ≤ sinh (log (1 + x)) := self_le_sinh_iff.mpr (log_nonneg (by linarith))
    _ = _ := by
      rw [sinh_eq, exp_neg, exp_log hp]
      field_simp
      ring

/-- Compare the first difference at two third moments. The secant argument
leaves the nonnegative numerator (w - v)(2 - w) after bounding log by its tangent. -/
theorem A_sub_log_mono {z v w : ℝ} (hv : 0 < 1 + 3 * z + v)
    (hvw : v ≤ w) (hw : w ≤ 2) :
    A z v - log (1 + 3 * z + v) ≤ A z w - log (1 + 3 * z + w) := by
  have hp : 0 < 1 + 3 * z + w := by linarith
  have hq := log_le_sub_one_of_pos (div_pos hp hv)
  rw [log_div hp.ne' hv.ne'] at hq
  have hb : (1 + 3 * z + w) / (1 + 3 * z + v) - 1 ≤ A z w - A z v := by
    unfold A
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hvw) (sub_nonneg.mpr hw)]
  linarith only [hq, hb]

end Logarithms

section Upper

variable {n z W t ell j H₂ J₂ detC : ℝ}

/-- Drop the nonnegative square terms in the two variance tests.
Only the sign of the horizontal trace of the square is needed. -/
theorem trace_bounds (hn : 60 ≤ n) (hH : 0 ≤ H₂)
    (hfull : H₂ + (2 * t - ell) ^ 2 + 4 * η n * t ^ 2 ≤ K n * W)
    (hrev : J₂ + η (n - 1) * j ^ 2 ≤ K (n - 1) * z) :
    0 ≤ W ∧ H₂ ≤ K n * W ∧ J₂ ≤ K (n - 1) * z := by
  have hn' : 0 ≤ n := by linarith
  have hη := η_nonneg hn'
  have hη' := η_nonneg (show 0 ≤ n - 1 by linarith)
  have hu : H₂ ≤ K n * W := by
    linarith only [hfull, sq_nonneg (2 * t - ell),
      show 0 ≤ 4 * η n * t ^ 2 by positivity]
  exact ⟨nonneg_of_mul_nonneg_right (hH.trans hu) (K_pos hn'), hu,
    by linarith only [hrev, show 0 ≤ η (n - 1) * j ^ 2 by positivity]⟩

/-- The log determinant deficit via the two trace bounds and Cauchy-Schwarz. -/
theorem log_deficit_le_sqrt (hn : 60 ≤ n) (hz : 0 < z) (hH : 0 ≤ H₂)
    (hHu : H₂ ≤ K n * W) (hJu : J₂ ≤ K (n - 1) * z)
    (hcs : (ell - j) ^ 2 ≤ H₂ * J₂)
    (hlog : ell - H₂ / 6 - (ell - j) / 3 ≤ log detC) :
    ell - log detC ≤ K n * W / 6 + √(K n * W * (K (n - 1) * z)) / 3 := by
  have hK := K_pos (show 0 ≤ n - 1 by linarith)
  have hprod : H₂ * J₂ ≤ K n * W * (K (n - 1) * z) :=
    (mul_le_mul_of_nonneg_left hJu hH).trans (mul_le_mul_of_nonneg_right hHu (by positivity))
  have he := Real.le_sqrt_of_sq_le (hcs.trans hprod)
  linarith only [hlog, he, hHu]

/-- Use K in the larger dimension and AM-GM to remove the square root. -/
theorem sqrt_error_le (hn : 60 ≤ n) (hz : 0 < z) (hW : 0 ≤ W) :
    K n * W / 6 + √(K n * W * (K (n - 1) * z)) / 3 ≤ K n * (z / 6 + W / 3) := by
  have hK := K_pos (show 0 ≤ n by linarith)
  have hprev := K_prev_le (show 1 ≤ n by linarith)
  have hroot : √(K n * W * (K (n - 1) * z)) ≤ (K n * W + K n * z) / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ K n * W * (K n * z) := by gcongr
      _ ≤ _ := by linarith only [sq_nonneg (K n * W - K n * z)]
  linarith only [hroot]

/-- The bound on W/z from (near) together with the dimension correction q. -/
theorem upper_coefficient (hn : 60 ≤ n) (hz : 0 < z)
    (hnear : W / z ≤ 1 + 3 * D n / (4 * (1 - D n))) :
    K n * (z / 6 + W / 3) ≤ 549 / 200 * z := by
  have hn' : 0 ≤ n := by linarith
  obtain ⟨hp, hb⟩ := D_bounds hn
  have hd : 0 < 1 - D n := by linarith
  have hK := K_pos hn'
  have hW := (div_le_iff₀ hz).mp hnear
  have hnum : (1 - 2 * D n / 3) * (1 / 2 + D n / (4 * (1 - D n))) ≤ 1 / 2 := by
    field_simp
    linarith only [mul_nonneg hp.le (show 0 ≤ 1 - 2 * D n by linarith)]
  calc
    _ ≤ K n * ((1 / 2 + D n / (4 * (1 - D n))) * z) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      calc
        _ ≤ z / 6 + (1 + 3 * D n / (4 * (1 - D n))) * z / 3 := by gcongr
        _ = _ := by ring
    _ ≤ 549 / 100 * (1 - 2 * D n / 3) * ((1 / 2 + D n / (4 * (1 - D n))) * z) := by
      unfold K
      gcongr
      exact q_le hn'
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hnum hz.le]

/-- The unconditional form of the upper estimate. When detC ≤ 1/u, its
left side is at least ell + log u. -/
theorem upper (hn : 60 ≤ n) (hz : 0 < z)
    (hnear : W / z ≤ 1 + 3 * D n / (4 * (1 - D n)))
    (hH : 0 ≤ H₂)
    (hfull : H₂ + (2 * t - ell) ^ 2 + 4 * η n * t ^ 2 ≤ K n * W)
    (hrev : J₂ + η (n - 1) * j ^ 2 ≤ K (n - 1) * z)
    (hcs : (ell - j) ^ 2 ≤ H₂ * J₂)
    (hlog : ell - H₂ / 6 - (ell - j) / 3 ≤ log detC) :
    0 ≤ W ∧ ell - log detC ≤ 549 / 200 * z := by
  obtain ⟨hW, hHu, hJu⟩ := trace_bounds hn hH hfull hrev
  refine ⟨hW, ?_⟩
  exact (log_deficit_le_sqrt hn hz hH hHu hJu hcs hlog).trans
    ((sqrt_error_le hn hz hW).trans (upper_coefficient hn hz hnear))

end Upper

section Smallness

variable {n z W t : ℝ}

/-- A weaker version of the estimate on W/z, sufficient for the trace test. -/
theorem W_le (hn : 60 ≤ n) (hz : 0 < z)
    (hnear : W / z ≤ 1 + 3 * D n / (4 * (1 - D n))) :
    W ≤ z / (1 - D n) := by
  obtain ⟨hp, hb⟩ := D_bounds hn
  have hd : 0 < 1 - D n := by linarith
  have h : 1 + 3 * D n / (4 * (1 - D n)) ≤ 1 / (1 - D n) := by
    field_simp
    linarith
  calc
    _ ≤ 1 / (1 - D n) * z := (div_le_iff₀ hz).mp (hnear.trans h)
    _ = _ := by ring

/-- The dimension-dependent upper bound for t and its numerical endpoint. -/
theorem t_bounds (hn : 60 ≤ n) (hz' : z ≤ D n ^ 2)
    (hW : 0 ≤ W) (hW' : W ≤ z / (1 - D n))
    (htrace : 4 * t ^ 2 ≤ n * (K n - n * μ n) * W) :
    t ≤ √((27 / 2) / (n + 6)) ∧ √((27 / 2) / (n + 6)) < 46 / 100 := by
  have hn' : 0 < n := by linarith
  have hd : 0 < 1 - D n := by linarith [(D_bounds hn).2]
  have hnum : 4 * t ^ 2 ≤ 4 * ((27 / 2) / (n + 6)) := by
    calc
      _ ≤ n * (K n - n * μ n) * W := htrace
      _ ≤ n * (3 / 2) * W := by gcongr; exact (K_sub_bounds hn'.le).2
      _ ≤ n * (3 / 2) * (D n ^ 2 / (1 - D n)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hW'.trans (div_le_div_of_nonneg_right hz' hd.le)
      _ = _ := by
        rw [show 1 - D n = n / (n + 6) by unfold D; field_simp; ring]
        unfold D
        field_simp
        ring
  refine ⟨Real.le_sqrt_of_sq_le (by linarith only [hnum]), ?_⟩
  rw [Real.sqrt_lt (by positivity) (by norm_num), div_lt_iff₀ (by positivity)]
  linarith

end Smallness

section Moments

variable {δ z w : ℝ}

/-- Since f = 1 + (R - 1)/δ and U(R - 1) = 0, the scalar form of
U(f³) is 1 + 3(z/δ²) + w/δ³. Rearrange it to isolate the numerator of A. -/
theorem moment_identity (hp : 0 < δ) (z w : ℝ) :
    2 * z + w = (2 - 3 * δ) * z +
      δ ^ 3 * ((1 + 3 * (z / δ ^ 2) + w / δ ^ 3) - 1) := by
  field_simp
  ring

/-- The third moment bound of §3 controls both w and the numerator of A. -/
theorem moment_bounds (hp : 0 < δ) (hb : δ ≤ 91 / 1000)
    (hz : 0 < z) (hz' : z ≤ δ ^ 2)
    (hf : 1 + 3 * (z / δ ^ 2) + w / δ ^ 3 ≤ 6) :
    w ≤ 5 * δ ^ 3 ∧ 2 * z + w ≤ 2 * δ ^ 2 * (1 + δ) := by
  have hw := moment_identity hp z w
  have hf' := mul_le_mul_of_nonneg_left hf (show 0 ≤ δ ^ 3 by positivity)
  have haux := mul_le_mul_of_nonneg_left hz' (show 0 ≤ 2 - 3 * δ by linarith)
  constructor
  · linarith only [hw, hf', mul_nonneg hp.le hz.le]
  · linarith only [hw, hf', haux]

theorem A_bounds (hp : 0 < δ) (hb : δ ≤ 91 / 1000) (hz : 0 < z)
    (hnear : -(3 * δ * z) / 4 ≤ w) (hm : 2 * z + w ≤ 2 * δ ^ 2 * (1 + δ)) :
    0 ≤ A z w ∧ A z w ≤ 6 * δ ^ 2 * (1 + δ) := by
  have hnum : 0 ≤ 2 * z + w := by
    linarith only [hnear, mul_nonneg (show 0 ≤ 2 - 3 * δ / 4 by linarith) hz.le]
  have hden : 1 ≤ 1 + 3 * z + w := by linarith
  unfold A
  refine ⟨div_nonneg (by positivity) (by linarith), ?_⟩
  calc
    _ ≤ 3 * (2 * z + w) := div_le_self (by positivity) hden
    _ ≤ _ := by linarith only [hm]

theorem linear_coefficient (hp : 0 < δ) (hb : δ ≤ 91 / 1000)
    (hA : A z w ≤ 6 * δ ^ 2 * (1 + δ)) :
    9 / 5 < 3 - 1 / (1 - δ) - A z w := by
  have h1 : 1 / (1 - δ) ≤ 1 / (1 - (91 / 1000 : ℝ)) := by
    have hd : 0 < 1 - δ := by linarith
    gcongr
  have h2 : A z w ≤ 6 * (91 / 1000 : ℝ) ^ 2 * (1 + 91 / 1000) :=
    hA.trans (by gcongr)
  linarith only [h1, h2]

end Moments

section LowerEndpoint

variable {δ z v x : ℝ}

/-- At the substituted moment v, retain the quadratic correction to log. -/
theorem correction_lower (hx : x = 3 * z + v) (hp : 0 ≤ x) :
    (3 * z + 2 * v - x ^ 2 / 2) / (1 + x) ≤ A z v - log (1 + x) := by
  calc
    _ = A z v - (x - x ^ 2 / (2 * (1 + x))) := by
      unfold A
      rw [add_assoc 1 (3 * z) v, ← hx]
      have hden : 0 < 1 + x := by positivity
      field_simp
      linarith only [hx]
    _ ≤ _ := by gcongr; exact log_one_add_upper hp

/-- Control the numerator and denominator at w₀ = -3δz/4. -/
theorem rational_lower (hp : 0 < δ) (hb : δ ≤ 91 / 1000)
    (hz : 0 < z) (hz' : z ≤ δ ^ 2) (hv : v = -(3 * δ * z) / 4)
    (hx : x = 3 * z + v) (hx' : 0 ≤ x) :
    z * ((3 - 3 / 2 * (91 / 1000) - 9 / 2 * (91 / 1000) ^ 2) /
      (1 + 3 * (91 / 1000) ^ 2)) ≤ (3 * z + 2 * v - x ^ 2 / 2) / (1 + x) := by
  have hzmax : z ≤ (91 / 1000 : ℝ) ^ 2 := hz'.trans (by gcongr)
  have hxmax : x ≤ 3 * z := by linarith only [hx, hv, mul_nonneg hp.le hz.le]
  have hx2 : x ^ 2 ≤ 9 * (91 / 1000) ^ 2 * z := by
    calc
      _ ≤ (3 * z) ^ 2 := by gcongr
      _ = 9 * z * z := by ring
      _ ≤ _ := by gcongr
  have hvmin := mul_le_mul_of_nonneg_right hb hz.le
  rw [← mul_div_assoc]
  have hnum : z * (3 - 3 / 2 * (91 / 1000) - 9 / 2 * (91 / 1000) ^ 2) ≤
      3 * z + 2 * v - x ^ 2 / 2 := by linarith only [hv, hvmin, hx2]
  exact div_le_div₀ ((mul_nonneg hz.le (by norm_num)).trans hnum) hnum
    (by positivity) (by linarith only [hxmax, hzmax])

/-- The final rational comparison is strict even at the rounded endpoint. -/
theorem lower_coefficient :
    (549 / 200 : ℝ) < (3 - 3 / 2 * (91 / 1000) - 9 / 2 * (91 / 1000) ^ 2) /
      (1 + 3 * (91 / 1000) ^ 2) := by norm_num

end LowerEndpoint

section Lower

variable {δ z w u s t M ell : ℝ}

/-- Minimize in w and apply the explicit estimate at the lower endpoint. -/
theorem A_sub_log_lower (hp : 0 < δ) (hb : δ ≤ 91 / 1000)
    (hz : 0 < z) (hz' : z ≤ δ ^ 2) (hnear : -(3 * δ * z) / 4 ≤ w)
    (hw : w ≤ 5 * δ ^ 3) :
    549 / 200 * z < A z w - log (1 + 3 * z + w) := by
  let v := -(3 * δ * z) / 4
  let x := 3 * z + v
  have hx : 0 ≤ x := by
    unfold x v
    linarith only [mul_nonneg (show 0 ≤ 3 - 3 * δ / 4 by linarith) hz.le]
  have hv : 0 < 1 + 3 * z + v := by rw [add_assoc]; exact add_pos_of_pos_of_nonneg zero_lt_one hx
  have hw' : w ≤ 2 := by
    calc
      _ ≤ 5 * δ ^ 3 := hw
      _ ≤ 5 * (91 / 1000 : ℝ) ^ 3 := by gcongr
      _ ≤ _ := by norm_num
  calc
    _ < z * ((3 - 3 / 2 * (91 / 1000) - 9 / 2 * (91 / 1000) ^ 2) /
        (1 + 3 * (91 / 1000) ^ 2)) := by
      rw [mul_comm (549 / 200 : ℝ)]
      exact mul_lt_mul_of_pos_left lower_coefficient hz
    _ ≤ (3 * z + 2 * v - x ^ 2 / 2) / (1 + x) :=
      rational_lower hp hb hz hz' rfl rfl hx
    _ ≤ A z v - log (1 + x) := correction_lower rfl hx
    _ = A z v - log (1 + 3 * z + v) := by rw [add_assoc]
    _ ≤ _ := A_sub_log_mono hv hnear hw'

/-- Separate the term depending on s via the vertical variance identity and
stationarity, using the estimate M ≤ s / (1 - δ). -/
theorem lower_decomposition (hu : 0 < u) (hden : 0 < 1 + 3 * z + w)
    (hbasic : 1 = s + u * (1 + 3 * z + w)) (ht : t = 1 - u * (1 + z))
    (hell : ell = 3 * t - M) (hM : M ≤ s / (1 - δ)) :
    A z w - log (1 + 3 * z + w) + ((3 - 1 / (1 - δ) - A z w) * s + log (1 - s))
      ≤ ell + log u := by
  have hs : 1 - s = u * (1 + 3 * z + w) := by linarith only [hbasic]
  have ht' : t - s = u * (2 * z + w) := by linarith only [hbasic, ht]
  have hA : A z w * (1 - s) = 3 * (t - s) := by
    rw [hs, ht']
    unfold A
    field_simp
  rw [show log (1 - s) = log u + log (1 + 3 * z + w) by
    rw [hs, log_mul hu.ne' hden.ne']]
  rw [show (3 - 1 / (1 - δ) - A z w) * s = 3 * s - s / (1 - δ) - A z w * s by ring]
  linarith only [hell, hM, hA]

/-- Lower half of the comparison. All bounds on s, u and A follow from
the indicated scalar data and the upper bound on t. -/
theorem lower (hp : 0 < δ) (hb : δ ≤ 91 / 1000)
    (hz : 0 < z) (hz' : z ≤ δ ^ 2) (hs : 0 ≤ s)
    (hbasic : 1 = s + u * (1 + 3 * z + w)) (ht : t = 1 - u * (1 + z))
    (hell : ell = 3 * t - M) (hM : M ≤ s / (1 - δ))
    (ht' : t < 46 / 100)
    (hf : 1 + 3 * (z / δ ^ 2) + w / δ ^ 3 ≤ 6)
    (hnear : -(3 * δ * z) / 4 ≤ w) :
    0 < u ∧ 549 / 200 * z < ell + log u := by
  have hu : 0 < u := pos_of_mul_pos_left
    (show 0 < u * (1 + z) by linarith only [ht, ht']) (by positivity)
  have hnum : 0 ≤ 2 * z + w := by
    linarith only [hnear, mul_nonneg (show 0 ≤ 2 - 3 * δ / 4 by linarith) hz.le]
  have hden : 0 < 1 + 3 * z + w := by linarith only [hz, hnum]
  have hst : s ≤ t := by linarith only [hbasic, ht, mul_nonneg hu.le hnum]
  obtain ⟨hw', hm⟩ := moment_bounds hp hb hz hz' hf
  have hA := (A_bounds hp hb hz hnear hm).2
  have hlin := linear_log_nonneg hs (hst.trans ht'.le) (linear_coefficient hp hb hA).le
  have hmain := A_sub_log_lower hp hb hz hz' hnear hw'
  refine ⟨hu, ?_⟩
  exact lt_of_lt_of_le (lt_add_of_lt_of_nonneg hmain hlin)
    (lower_decomposition hu hden hbasic ht hell hM)

end Lower

section Comparison

variable {n z w W s u t M ell j H₂ J₂ detC : ℝ}

/-- Convert the separating bounds into the strict multiplicative comparison. -/
theorem strict_of_bounds (hu : 0 < u) (hdet : 0 < detC)
    (hup : ell - log detC ≤ 549 / 200 * z) (hlo : 549 / 200 * z < ell + log u) :
    1 < u * detC := by
  by_contra! h
  have hle : detC ≤ 1 / u := (le_div_iff₀ hu).mpr (by rwa [mul_comm])
  have hlog := log_le_log hdet hle
  rw [one_div, log_inv] at hlog
  have hupper : ell + log u ≤ 549 / 200 * z := by linarith only [hlog, hup]
  exact hlo.not_ge hupper

/-- Section 4, strict comparison for n ≥ 60, starting from the scalar data
of §§2–3. Here H₂ and J₂ stand for tr(H²) and tr(J²), and detC is the
determinant of the positive definite base covariance. The assumption hM
is the moment form of R ≥ 1 - D n. The assumptions hv and hf are the
variance and third moment bounds on f expressed in terms of z and w. -/
theorem strict_comparison (hn : 60 ≤ n)
    (hz : 0 < z) (hs : 0 ≤ s) (hH : 0 ≤ H₂) (hdet : 0 < detC)
    (hbasic : 1 = s + u * (1 + 3 * z + w))
    (ht : t = 1 - u * (1 + z)) (hell : ell = 3 * t - M)
    (hM : (1 - D n) * M ≤ s)
    (hfull : H₂ + (2 * t - ell) ^ 2 + 4 * η n * t ^ 2 ≤ K n * W)
    (htrace : 4 * t ^ 2 ≤ n * (K n - n * μ n) * W)
    (hrev : J₂ + η (n - 1) * j ^ 2 ≤ K (n - 1) * z)
    (hcs : (ell - j) ^ 2 ≤ H₂ * J₂)
    (hlog : ell - H₂ / 6 - (ell - j) / 3 ≤ log detC)
    (hv : z / D n ^ 2 ≤ (n - 1) / (n - 1 + 2))
    (hf : 1 + 3 * (z / D n ^ 2) + w / D n ^ 3 ≤ 6)
    (hwnear : -(3 * D n * z) / 4 ≤ w)
    (hWnear : W / z ≤ 1 + 3 * D n / (4 * (1 - D n))) :
    1 < u * detC := by
  obtain ⟨hp, hb⟩ := D_bounds hn
  have hz' := z_le_sq hn hv
  obtain ⟨hW, hup⟩ := upper hn hz hWnear hH hfull hrev hcs hlog
  obtain ⟨ht₁, ht₂⟩ := t_bounds hn hz' hW (W_le hn hz hWnear) htrace
  have hM' : M ≤ s / (1 - D n) :=
    (le_div_iff₀ (by linarith only [hb])).mpr (by rwa [mul_comm])
  obtain ⟨hu, hlo⟩ := lower hp hb hz hz' hs hbasic ht hell hM' (ht₁.trans_lt ht₂)
    hf hwnear
  exact strict_of_bounds hu hdet hup hlo

end Comparison

end High
end Segments
