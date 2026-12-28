-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastBox
public import Segments.CapInterval

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false

-- Exact Boolean implementation of the primary test.
namespace Fast

def bandVal (p : Primary.Band Q) : Primary.Band ℚ :=
  ⟨p.n.val, p.xl.val, p.xu.val, p.a.val, p.δ.val, p.B.val, p.ε.val,
    p.F₅.val, p.F₃.val, p.V.val⟩

def band (p : Primary.Band ℚ) : Primary.Band Q :=
  ⟨Q.ofRat p.n, Q.ofRat p.xl, Q.ofRat p.xu, Q.ofRat p.a, Q.ofRat p.δ, Q.ofRat p.B,
    Q.ofRat p.ε, Q.ofRat p.F₅, Q.ofRat p.F₃, Q.ofRat p.V⟩

@[simp] theorem bandVal_band (p : Primary.Band ℚ) : bandVal (band p) = p := by
  simp [bandVal, band]

variable (p : Primary.Band Q) (l m : Q)

def ft : Q := p.a / (1 + p.a*Q.sq p.xu)
def beta : Q := 3 - 1/p.B
def gain : Q := p.a/p.B - 3 - p.ε
def tighten := max l (p.xl * ft p)
def floorAt (u : Q) : Q :=
  4*u*Q.sq p.B + Q.sq u * (4/5*p.F₅ - 4*Q.sq p.B*p.F₃ - 8*p.B^3*p.ε*Q.sq p.xu)
def lower := max 0 (1 - p.xu*m)
def upper := 1 - p.xl * tighten p l
def floor :=
  min (3/2) (max 0 (min (floorAt p (lower p m)) (floorAt p (upper p l))))

def box : Box.Data Q :=
  let η := eta p.n
  let F := floor p l m
  ⟨p.n-1, p.xl, p.xu, tighten p l, m, lower p m, upper p l, ft p, beta p, gain p, η,
   F/(K p.n - (1+η)*F), p.V⟩

def impossible : Bool := Q.le 1 (p.xl*l) || Q.lt m (p.xl * ft p)

def allowed : Bool :=
  Q.le 1 (beta p) && (gain p).positive && Q.lt ((1 + eta p.n) * floor p l m) (K p.n)

def admissible : Bool := p.δ.positive && p.B.positive && Q.le (Q.sq p.B) (2*Q.sq (1-6/(p.n+6)))

/-- Use this directly when the enclosing band or the endpoints already use Q. -/
def check : Bool :=
  admissible p && (impossible p l m || allowed p l m && accept (box p l m))

@[simp] theorem val_ft :
    (ft p).val = (bandVal p).ft := by
  simp [ft, Primary.Band.ft, bandVal]

@[simp] theorem val_beta :
    (beta p).val = (bandVal p).beta := by
  simp [beta, Primary.Band.beta, bandVal]

@[simp] theorem val_gain :
    (gain p).val = (bandVal p).gain := by
  simp [gain, Primary.Band.gain, bandVal]

@[simp] theorem val_tighten :
    (tighten p l).val = (bandVal p).tighten l.val := by
  simp [tighten, Primary.Band.tighten, bandVal]

@[simp] theorem val_upper :
    (upper p l).val = (bandVal p).upper l.val := by
  simp [upper, Primary.Band.upper, bandVal]

@[simp] theorem val_floorAt (u : Q) :
    (floorAt p u).val = (bandVal p).floorAt u.val := by
  simp [floorAt, Primary.Band.floorAt, bandVal]

@[simp] theorem val_lower :
    (lower p m).val = (bandVal p).lower m.val := by
  simp [lower, Primary.Band.lower, bandVal]

@[simp] theorem val_floor :
    (floor p l m).val = (bandVal p).floor l.val m.val := by
  simp [floor, Primary.Band.floor, bandVal]

@[simp] theorem val_box : boxVal (box p l m) = (bandVal p).box l.val m.val := by
  simp [box, boxVal, Primary.Band.box, bandVal]

@[simp] theorem impossible_iff :
    impossible p l m = true ↔ (bandVal p).impossible l.val m.val := by
  simp [impossible, Primary.Band.impossible, bandVal]

@[simp] theorem allowed_iff :
    allowed p l m = true ↔ (bandVal p).allowed l.val m.val := by
  simp [allowed, Primary.Band.allowed, bandVal, and_assoc]

@[simp] theorem admissible_iff : admissible p = true ↔ (bandVal p).admissible := by
  simp [admissible, Primary.Band.admissible, bandVal, and_assoc]

theorem check_iff : check p l m = true ↔ (bandVal p).pass l.val m.val := by
  simp [check, Primary.Band.pass, accept_iff]

/-- Drop-in Boolean version of the rational predicate. -/
def pass (a : Primary.Band ℚ) (lo hi : ℚ) : Bool :=
  check (band a) (Q.ofRat lo) (Q.ofRat hi)

theorem pass_iff (a : Primary.Band ℚ) (lo hi : ℚ) :
    pass a lo hi = true ↔ a.pass lo hi := by
  simp [pass, check_iff]

theorem pass_sound {a : Primary.Band ℚ} {lo hi : ℚ}
    (h : pass a lo hi = true) : a.pass lo hi :=
  (pass_iff a lo hi).mp h

theorem pass_eq_decide (a : Primary.Band ℚ) (lo hi : ℚ) :
    pass a lo hi = decide (a.pass lo hi) := by
  rw [Bool.eq_iff_iff, pass_iff, decide_eq_true_iff]

end Fast
end Segments
