-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Axis

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false
namespace Axis

namespace Calc

/-! Unreduced signed fractions for evaluation by the Lean kernel. -/
structure F where
  p : ℕ
  m : ℕ
  d : ℕ
  hd : d ≠ 0

def ofN (n : ℕ) : F := ⟨n,0,1,by decide⟩
instance (n : ℕ) : OfNat F n := ⟨ofN n⟩
instance : Add F := ⟨fun a b => ⟨a.p*b.d+b.p*a.d,a.m*b.d+b.m*a.d,a.d*b.d,
  mul_ne_zero a.hd b.hd⟩⟩
instance : Sub F := ⟨fun a b => ⟨a.p*b.d+b.m*a.d,a.m*b.d+b.p*a.d,a.d*b.d,
  mul_ne_zero a.hd b.hd⟩⟩
instance : Mul F := ⟨fun a b => ⟨a.p*b.p+a.m*b.m,a.m*b.p+a.p*b.m,a.d*b.d,
  mul_ne_zero a.hd b.hd⟩⟩
def power (a : F) : ℕ → F
  | 0 => 1
  | k+1 => power a k * a
instance : Pow F ℕ := ⟨power⟩
def divide (a b : F) : F :=
  if h : b.m < b.p then
    ⟨a.p*b.d,a.m*b.d,a.d*(b.p-b.m),mul_ne_zero a.hd (Nat.sub_pos_of_lt h).ne'⟩
  else if h : b.p < b.m then
    ⟨a.m*b.d,a.p*b.d,a.d*(b.m-b.p),mul_ne_zero a.hd (Nat.sub_pos_of_lt h).ne'⟩
  else 0
instance : Div F := ⟨divide⟩
instance : LE F := ⟨fun a b => a.p*b.d+b.m*a.d ≤ a.m*b.d+b.p*a.d⟩
instance : DecidableLE F := fun a b => inferInstanceAs
  (Decidable (a.p*b.d+b.m*a.d ≤ a.m*b.d+b.p*a.d))
instance : Min F := ⟨fun a b => if a ≤ b then a else b⟩
instance : Max F := ⟨fun a b => if a ≤ b then b else a⟩

def roundUp (a : F) : ℤ := -(((a.m:ℤ)-a.p) / (a.d:ℤ))
def roundDown (a : F) : ℕ := (a.p-a.m) / a.d

structure Input where
  b : F
  q : F
  e : F
  beta : F

def raw (b q e β : ℕ) : Input :=
  ⟨(ofN b)/10000,(ofN q)/10000,(ofN e)/10000,103/100*((ofN β)/10000)⟩

def tab : Fin 17 → Input :=
  ![raw 2540 41621 15369 8860,
    raw 2941 36515 13147 7162,
    raw 3230 32498 10559 5301,
    raw 3373 30813 9481 4566,
    raw 3511 29320 8513 3929,
    raw 3643 27998 7636 3374,
    raw 3766 26834 6837 2887,
    raw 3882 25806 6105 2459,
    raw 4090 24094 4815 1752,
    raw 2388 36571 6276 2580,
    raw 2598 33603 4904 1816,
    raw 2777 31703 4454 1583,
    raw 2960 29991 4037 1374,
    raw 3144 28451 3647 1187,
    raw 2246 35860 1557 351,
    raw 2525 32564 1156 226,
    raw 2716 30680 1055 198]

def massQ (k : F) := 1-k+k^2/3
def endpointQ (k : F) := massQ k / (1/3-k/2+k^2/5)
def step (n g : ℕ) := (g + n / g)/2
/-- A checked candidate for the integer square root. The fallback makes
the definition correct without a restriction on the radicand. -/
def approx (n : ℕ) : ℕ :=
  let f := step n
  let g := f (f (f (f (f (f (f (f (f (f (f (f 2000000000)))))))))))
  if g^2 ≤ n ∧ n < (g+1)^2 then g else Nat.sqrt n

def downQ (x : F) := (ofN (approx (roundDown (10^18*x))))/10^9
def hiQ (v p : F) := min 1 (downQ (p/v)+1/10^9)
def loQ (v p : F) := min 1 (downQ (p/v))
def tailQ (v r : F) := v*(1-r)^6*(1+6*r)/21
def small1Q (k r : F) :=
  r*(endpointQ k*r^2)/massQ k*(2/3-k*r/2+2*k^2*r^2/15)
def small2Q (k r : F) :=
  r*(endpointQ k*r^2)^2/massQ k*(8/15-k*r/3+8*k^2*r^2/105)
def upper1Q (k p : F) :=
  if endpointQ k ≤ p then p-1 else small1Q k (hiQ (endpointQ k) p)
def upper2Q (k p : F) :=
  if endpointQ k ≤ p then p^2-2*p+(endpointQ k)^2*(1/5-k/3+k^2/7)/massQ k
  else small2Q k (hiQ (endpointQ k) p)

structure Triple where
  zero : ℤ
  star : ℤ
  slope : ℤ
  deriving DecidableEq, Repr

def atGrid (u : Input) (i : ℕ) : Triple :=
  let v := endpointQ (ofN i/2048:F)
  let k := (ofN i+1:F)/2048
  let a := 3*u.q/4
  let w := hiQ v u.q
  let ν := 1/(1-(1-w)^5*(1+5*w))
  let t := max 0 ((tailQ v (hiQ v a)-tailQ v (loQ v u.q))/(u.q-a))
  let r := loQ (endpointQ k) u.e
  let τ := (u.beta/ν)/small1Q k r
  let c := upper2Q k a + (u.q-a)*(upper1Q k u.q + upper1Q k a) -
    2*τ*(u.q-endpointQ k*r^2)*small1Q k r + (τ^2-2*τ)*small2Q k r
  let slope := ν*(1-t)/(2*u.b)
  let g := 3/5*(1-ν*u.q) + ν*u.b/2*c + slope*(3/5)^2
  ⟨roundUp (10^7*g),roundUp (10^7*(g+slope*(11/200))),roundUp (10^7*slope)⟩

def merge (a b : Triple) : Triple :=
  ⟨max a.zero b.zero,max a.star b.star,max a.slope b.slope⟩

def block (u : Input) (i : ℕ) : ℕ → Triple
  | 0 => atGrid u i
  | n+1 => merge (block u i n) (block u (i+2^n) n)

/-- Ceiling coefficients at denominator ten million, in the order of `rows`. -/
def values : Fin 17 → Triple :=
  ![⟨-4598450,-3512724,19956423⟩,
    ⟨-3345747,-2405864,17405632⟩,
    ⟨-1964169,-1106072,16032721⟩,
    ⟨-1400258,-577352,15448502⟩,
    ⟨-901526,-109804,14935201⟩,
    ⟨-458270,305880,14485175⟩,
    ⟨-62166,678078,14099125⟩,
    ⟨292634,1011747,13760413⟩,
    ⟨894641,1578918,13209335⟩,
    ⟨-179125,977763,21433459⟩,
    ⟨467106,1532299,19861295⟩,
    ⟨704782,1702708,18700591⟩,
    ⟨924703,1862331,17663430⟩,
    ⟨1127113,2011246,16746551⟩,
    ⟨1464762,2694817,22828542⟩,
    ⟨1687158,2783502,20504573⟩,
    ⟨1786344,2807089,19195649⟩]

end Calc
end Axis
end Segments
