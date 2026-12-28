-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Fast
public import Segments.Quadrature

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false

-- Optional direct entry point for a whole cap interval.
namespace Fast

def down10 (x : Q) : Q := ⟨x.down 10000000000, 0, 10000000000, by decide⟩

@[simp] theorem val_down10 (x : Q) : (down10 x).val = Primary.Ends.down10 x.val := by
  simp [down10, Q.val, Primary.Ends.down10]

def inverseBracket (n : ℕ) (q c L : Q) : Q :=
  q ^ n * L - series n (fun j =>
    let i := 1 + j
    q ^ (n - i) * ((1 - (1 - c) ^ i) / Q.nat i))

def inverseRHS (h : ℕ) (p c d D L : Q) : Q :=
  Q.nat h * (c * p) / D * inverseBracket (h - 1) (1 + d * (c * p) / D) c L +
    (1 - c) ^ h * p / (D + d * p) - 1

def atanh12 (r : Q) : Q :=
  2 * series 12 (fun i => r ^ (2 * i + 1) / (2 * Q.nat i + 1)) +
    2 * r ^ 25 / (25 * (1 - r.sq))

def W12 (h : ℕ) (p c d D : Q) : Q :=
  inverseRHS h p c d D (atanh12 (D / (D + 2 * d * p)))

@[simp] theorem val_inverseBracket (n : ℕ) (q c L : Q) :
    (inverseBracket n q c L).val = Cap.inverseBracket n q.val c.val L.val := by
  have he : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext i
    simp
  rw [Cap.inverseBracket, he, Finset.sum_Ico_eq_sum_range]
  simp [inverseBracket]

@[simp] theorem val_inverseRHS (h : ℕ) (p c d D L : Q) :
    (inverseRHS h p c d D L).val = Cap.inverseRHS h p.val c.val d.val D.val L.val := by
  simp [inverseRHS, Cap.inverseRHS]

@[simp] theorem val_atanh12 (r : Q) : (atanh12 r).val = Cap.atanh12 r.val := by
  simp [atanh12, Cap.atanh12]

@[simp] theorem val_W12 (h : ℕ) (p c d D : Q) :
    (W12 h p c d D).val = Cap.W12Rat h p.val c.val d.val D.val := by
  simp [W12, Cap.W12Rat, Cap.W12OfP]

def endsVal (a : Primary.Ends Q) : Primary.Ends ℚ :=
  ⟨a.peak.val, a.vl.val, a.vu.val, a.xl.val, a.xu.val, a.r₀.val, a.F3l.val,
    a.F3u.val, a.F5l.val, a.Wu.val⟩

/-- Retain the existing integer moment recurrence. Keep rounded values in Q. -/
def ends (h : ℕ) (l r : ℚ) : Primary.Ends Q :=
  let D := 6 / ((h:ℚ) + 7)
  let d := 1 - D
  let vl := down10 (Q.ofRat (Cap.vq h l))
  let vu := ceil10 (Q.ofRat (Cap.vq h r))
  let rate := if vl.positive then
      min 1 (ceil10 (Q.nat h * Q.ofRat (Cap.mq h l) / (3 * vl))) else 1
  ⟨down10 (1 / Q.ofRat (Cap.Pq h l)), vl, vu,
   Q.ofRat D * (up vl - 1 / 100000000), Q.ofRat D * up vu, rate,
   down10 (Q.ofRat (Cap.Fq h l d D 3)), ceil10 (Q.ofRat (Cap.Fq h r d D 3)),
   down10 (Q.ofRat (Cap.Fq h l d D 5)),
   ceil10 (W12 h (Q.ofRat (Cap.Pq h r)) (Q.ofRat r) (Q.ofRat d) (Q.ofRat D))⟩

@[simp] theorem val_ends (h : ℕ) (l r : ℚ) :
    endsVal (ends h l r) = Primary.Ends.make h l r := by
  have hv : 0 ≤ Primary.Ends.down10 (Cap.vq h l) := by unfold Primary.Ends.down10; positivity
  have he : (0 < Primary.Ends.down10 (Cap.vq h l)) ↔
      ¬ Primary.Ends.down10 (Cap.vq h l) = 0 := by
    exact (lt_iff_le_and_ne.trans (and_iff_right hv)).trans ne_comm
  simp [endsVal, ends, Primary.Ends.make, apply_ite Q.val, he, ite_not]

def convertEnds (h I : Q) (a : Primary.Ends Q) : Primary.Band Q :=
  let n := h+1
  let D := 6/(h+7)
  let d := 1-D
  let δ := min (11/40) (a.peak/(h+3))
  let B := d+D*δ
  let ε := 9*D*δ^4/B*a.r₀*I
  let base := K n*(1+3*D/(4*d))
  let V := if a.xl.positive then min base (K n*a.Wu/a.xl.sq) else base
  let A := max (3-3*D/4) ((a.F3l-1)/a.xu.sq)
  ⟨n,a.xl,a.xu,A,δ,B,ε,a.F5l,a.F3u,V⟩

@[simp] theorem val_convertEnds (h I : Q) (a : Primary.Ends Q) :
    bandVal (convertEnds h I a) = (endsVal a).convert h.val I.val := by
  by_cases hx : 0 < a.xl.val <;>
    simp [bandVal, convertEnds, Primary.Ends.convert, endsVal, hx]

/- The same grid products as Pair.Quadrature, expressed directly using
kernel natural-number primitives. The equality below is definitional. -/
namespace Grid

def gap (k i : ℕ) := Nat.sub (Nat.pow 256 k) (Nat.pow i k)

def den (n i : ℕ) := if i = 256 then 1 else gap (Nat.add n 2) i

def num (n i : ℕ) :=
  Nat.sub (gap (Nat.add n 2) i)
    (Nat.mul (Nat.mul (Nat.add n 2) (Nat.pow i (Nat.add n 1))) (Nat.sub 256 i))

def ticks (n i : ℕ) :=
  let a := num n i
  let b := den n i
  let d := den n (Nat.add i 1)
  let f := Nat.mul (Nat.pow (Nat.sub 256 i) 2) (Nat.pow 256 n)
  let g := Nat.mul (Nat.pow 256 2) (gap n i)
  let diff := Nat.sub (Nat.mul a d) (Nat.mul (num n (Nat.add i 1)) b)
  let x := Nat.mul a (Nat.pow (Nat.add (Nat.mul (Nat.add n 1) b) a) 2)
  let p := Nat.mul (Nat.mul x f) diff
  let q := Nat.mul (Nat.mul (Nat.pow b 4) g) d
  Nat.div (Nat.sub (Nat.add (Nat.mul 10000000000 p) q) 1) q

def integral (n : ℕ) : Q :=
  ⟨Nat.rec 0 (fun i acc => Nat.add acc (ticks n i)) 256, 0, 10000000000, by decide⟩

@[simp] theorem val_integral (n : ℕ) : (integral n).val = Pair.Iq n := by
  have heq : ticks = Pair.Quadrature.ticks := rfl
  have he : ∀ k : ℕ, Nat.rec 0 (fun i acc => Nat.add acc (ticks n i)) k =
      Pair.Quadrature.total n k := by
    rw [heq]
    intro k
    rfl
  change ((↑(Nat.rec 0 (fun i acc => Nat.add acc (ticks n i)) 256 : ℕ) : ℚ) - ↑(0 : ℕ)) /
      ↑(10000000000 : ℕ) = _
  rw [he, Pair.Iq, Nat.cast_zero, sub_zero, Nat.cast_ofNat]

end Grid

def setup (h : ℕ) (a b : ℚ) : Primary.Band Q :=
  convertEnds (Q.nat h) (Grid.integral (h+1)) (ends h a b)

@[simp] theorem val_setup (h : ℕ) (a b : ℚ) :
    bandVal (setup h a b) = (Primary.Ends.make h a b).convert (h:ℚ) (Pair.Iq (h+1)) := by
  simp [setup]

/-- Entry point when the cap interval [a,b] and scale interval [l,m]
are rational. The base dimension h is one less than the paper's n. -/
def primary (h : ℕ) (a b l m : ℚ) : Bool :=
  check (setup h a b) (Q.ofRat l) (Q.ofRat m)

theorem primary_iff (h : ℕ) (a b l m : ℚ) :
    primary h a b l m = true ↔
    ((Primary.Ends.make h a b).convert (h:ℚ) (Pair.Iq (h+1))).pass l m := by
  simp [primary, check_iff]

theorem primary_sound {h : ℕ} {a b l m : ℚ} (hp : primary h a b l m = true) :
    ((Primary.Ends.make h a b).convert (h:ℚ) (Pair.Iq (h+1))).pass l m :=
  (primary_iff h a b l m).mp hp

theorem primary_eq_decide (h : ℕ) (a b l m : ℚ) :
    primary h a b l m =
      decide (((Primary.Ends.make h a b).convert (h:ℚ) (Pair.Iq (h+1))).pass l m) := by
  rw [Bool.eq_iff_iff, primary_iff, decide_eq_true_iff]

end Fast
end Segments
