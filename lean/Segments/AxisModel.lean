-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.AxisCross

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false
namespace Axis

/-! The tilted square density of the comparison on the upper support bracket. -/

def mass (k : ℝ) := 1-k+k^2/3
def second (k : ℝ) := 1/3-k/2+k^2/5
def endpoint (k : ℝ) := mass k / second k
def pdf (k w : ℝ) := (1-k*w)^2 / mass k
def model (k : ℝ) (A : ℝ → ℝ) := moment (pdf k) (fun w => A (sq (endpoint k) w))
def I₁ (k p : ℝ) := model k (put p)
def I₂ (k p : ℝ) := model k (fun s => put p s ^ 2)

variable {k p q s : ℝ} {A B : ℝ → ℝ}

theorem mass_pos (k : ℝ) : 0 < mass k := by
  unfold mass
  nlinarith [sq_nonneg (2*k-3)]

theorem second_pos (k : ℝ) : 0 < second k := by
  unfold second
  nlinarith [sq_nonneg (4*k-5)]

theorem endpoint_pos (k : ℝ) : 0 < endpoint k := div_pos (mass_pos k) (second_pos k)

theorem endpoint_bounds (hk : k ∈ unitI) : endpoint k ∈ Icc 3 10 := by
  rw [endpoint, mem_Icc, le_div_iff₀ (second_pos k), div_le_iff₀ (second_pos k)]
  unfold mass second
  constructor <;> nlinarith [hk.1,hk.2]

@[simp] theorem endpoint_zero : endpoint 0 = 3 := by norm_num [endpoint,mass,second]
@[simp] theorem endpoint_one : endpoint 1 = 10 := by norm_num [endpoint,mass,second]

theorem pdf_nonneg (k w : ℝ) : 0 ≤ pdf k w := div_nonneg (sq_nonneg _) (mass_pos _).le
theorem pdf_cont (k : ℝ) : Continuous (pdf k) := by unfold pdf; fun_prop
theorem pdf_int (k : ℝ) : IntegrableOn (pdf k) unitI :=
  (pdf_cont k).continuousOn.integrableOn_compact isCompact_Icc

theorem int_pow {s : ℝ} (hs : 0 ≤ s) (i : ℕ) :
    (∫ w in Icc 0 s, w^i) = s^(i+1)/((i:ℝ)+1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs, integral_pow]
  simp

theorem int_pdf_pow (k : ℝ) {s : ℝ} (hs : 0 ≤ s) (i : ℕ) :
    (∫ w in Icc 0 s, pdf k w * w^i) =
      (s^(i+1)/(i+1:ℝ) - 2*k*(s^(i+1+1)/(i+2:ℝ)) +
        k^2*(s^(i+2+1)/(i+3:ℝ))) / mass k := by
  have he (w : ℝ) : pdf k w * w^i =
      (w^i - 2*k*w^(i+1)+k^2*w^(i+2)) / mass k := by
    rw [pdf,pow_add,pow_add]
    ring
  have hi (f : ℝ → ℝ) (h : Continuous f) : IntegrableOn f (Icc 0 s) :=
    h.continuousOn.integrableOn_compact isCompact_Icc
  simp_rw [he]
  rw [integral_div, integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    integral_sub (hi _ (by fun_prop)) (hi _ (by fun_prop)), integral_const_mul, integral_const_mul,
    int_pow hs, int_pow hs, int_pow hs]
  push_cast
  ring

theorem pdf_mass (k : ℝ) : (∫ w in unitI, pdf k w) = 1 := by
  have h := int_pdf_pow k zero_le_one 0
  norm_num at h
  rw [unitI,h,div_eq_iff (mass_pos k).ne',mass]
  ring

theorem pdf_second (k V : ℝ) : moment (pdf k) (sq V) = V*(second k / mass k) := by
  unfold sq
  rw [moment_mul, moment, unitI,int_pdf_pow k zero_le_one 2]
  norm_num [second]
  ring_nf
  simp

theorem pdf_normalized (k : ℝ) : moment (pdf k) (sq (endpoint k)) = 1 := by
  rw [pdf_second,endpoint]
  have := mass_pos k
  have := second_pos k
  field_simp

theorem model_integrable (k : ℝ) (hA : Continuous A) :
    IntegrableOn (fun w => pdf k w * A (sq (endpoint k) w)) unitI :=
  (pdf_int _).mul_continuousOn (by unfold sq; fun_prop) isCompact_Icc

theorem model_mono (k : ℝ) (hA : Continuous A) (hB : Continuous B)
    (h : ∀ x, A x ≤ B x) : model k A ≤ model k B :=
  moment_mono (pdf_int _) (fun w _ => pdf_nonneg k w)
    (by unfold sq; fun_prop) (by unfold sq; fun_prop) (fun _ _ => h _)

theorem model_add (k : ℝ) (hA : Continuous A) (hB : Continuous B) :
    model k (fun s => A s+B s) = model k A + model k B := by
  simp only [model,moment,mul_add,integral_add (model_integrable k hA) (model_integrable k hB)]

theorem model_sub (k : ℝ) (hA : Continuous A) (hB : Continuous B) :
    model k (fun s => A s-B s) = model k A - model k B := by
  simp only [model,moment,mul_sub,integral_sub (model_integrable k hA) (model_integrable k hB)]

theorem model_mul (k c : ℝ) (A : ℝ → ℝ) :
    model k (fun s => c*A s) = c*model k A :=
  moment_mul _ (fun w => A (sq (endpoint k) w)) _

theorem I₁_mono (k : ℝ) (hp : p ≤ q) : I₁ k p ≤ I₁ k q :=
  model_mono k (by unfold put; fun_prop) (by unfold put; fun_prop)
    fun s => max_le_max (sub_le_sub_right hp s) le_rfl

theorem I₂_mono (k : ℝ) (hp : p ≤ q) : I₂ k p ≤ I₂ k q :=
  model_mono k (by unfold put; fun_prop) (by unfold put; fun_prop)
    fun s => pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_right hp s) le_rfl) _

def cost (k a q e τ : ℝ) : ℝ :=
  I₂ k a + (q-a)*(I₁ k q+I₁ k a) - 2*τ*(q-e)*I₁ k e + (τ^2-2*τ)*I₂ k e

theorem model_majorant (k M b a q e τ : ℝ) :
    model k (majorant M b a q e τ) = 2*b*M*τ*I₁ k e + b^2*cost k a q e τ := by
  unfold majorant cost I₁ I₂
  rw [model_add k (by unfold put; fun_prop) (by unfold put; fun_prop),model_mul,model_mul,
    model_add k (by unfold put; fun_prop) (by unfold put; fun_prop),
    model_sub k (by unfold put; fun_prop) (by unfold put; fun_prop),
    model_add k (by unfold put; fun_prop) (by unfold put; fun_prop),model_mul,
    model_add k (by unfold put; fun_prop) (by unfold put; fun_prop),model_mul,model_mul]

end Axis
end Segments
