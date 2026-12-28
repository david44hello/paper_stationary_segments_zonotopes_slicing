-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FourFastAxis
public import Segments.FourFastTests

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false

-- Exact and branch-guided versions of the dimension four peak test.
namespace FourFast
open Fast Subdivision

/-- The cap on F makes the common strict denominator check automatic.
In particular none of the eigenvalue routes has to compute F. -/
theorem den_pos (a b l u v : ℚ) : 0 < Four.den (FourLine.F a b l u v) := by
  have h := (FourLine.F_bounds a b l u v).2
  unfold Four.den Box.Data.eta Box.Data.K Box.Data.ratio
  norm_num
  linarith only [h]

abbrev Routes := Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool

def allRoutes (line trace base plane below shift corner : Bool) : Bool :=
  line || (trace || ((base || below && (shift || corner)) || plane))

/-- A hint selects one alternative. The restriction on the upper endpoint
belongs to both axis tests. Out-of-range hints are rejected. -/
def route (k : ℕ) (line trace base plane below shift corner : Bool) : Bool :=
  match k with
  | 0 => line
  | 1 => trace
  | 2 => base
  | 3 => plane
  | 4 => below && shift
  | 5 => below && corner
  | _ => false

theorem route_sound (k : ℕ) (line trace base plane below shift corner : Bool)
    (h : route k line trace base plane below shift corner = true) :
    allRoutes line trace base plane below shift corner = true := by
  unfold route at h
  unfold allRoutes
  split at h <;> simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.false_eq_true] at * <;> tauto

/-- Keep the alternatives as arguments so kernel reduction only needs the
selected comparisons. All quantities depending only on p use the same terms
across the peak intervals of that rectangle. -/
def test (run : Routes) (p : Rect) (l h : Q) : Bool :=
  let a := A p l
  let s := slope p l
  let e := a + s * tl p
  let τ := e.plus 3
  let f := F p l
  let r := baseBound (endpoints p).xu
  let r' := min r (axisValue (zu p) h)
  Q.le 1 l && (a.nonneg && (s.nonneg &&
    run (((tu p).scale 3).lt e)
      (tracePass p f)
      (shiftPass r τ (ul p) (zu p))
      (planePass (endpoints p).Wu (zu p) (tl p) (tu p) (f / den f) a s)
      (h.lt 2)
      (shiftPass r' τ (ul p) (zu p))
      (cornerPass r' τ (ul p) h)))

theorem test_iff (p : Rect) (l h : Q) :
    test allRoutes p l h = true ↔ Four.peakTest p l.val h.val = true := by
  simp [test, allRoutes, Four.peakTest, Four.extra, Four.eigenPass, den_pos,
    tracePass_iff, shiftPass_iff, cornerPass_iff, planePass_iff]

theorem test_sound {p : Rect} {l h : Q} {k : ℕ}
    (hp : test (route k) p l h = true) : Four.peakTest p l.val h.val = true := by
  apply (test_iff p l h).mp
  simp only [test, Bool.and_eq_true] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1, route_sound k _ _ _ _ _ _ _ hp.2.2.2⟩

def peakTest (p : Rect) (l h : ℚ) : Bool :=
  test allRoutes p (Q.ofRat l) (Q.ofRat h)

/-- Hint 0 checks the line, 1 the trace, 2 the base shift, 3 the supporting
plane, 4 the axis shift, and 5 the axis corner. -/
def peakTestAt (p : Rect) (l h : ℚ) (k : ℕ) : Bool :=
  test (route k) p (Q.ofRat l) (Q.ofRat h)

theorem peakTest_iff (p : Rect) (l h : ℚ) :
    peakTest p l h = true ↔ Four.peakTest p l h = true := by
  rw [peakTest, test_iff, Q.val_ofRat, Q.val_ofRat]

theorem peakTest_eq (p : Rect) (l h : ℚ) : peakTest p l h = Four.peakTest p l h :=
  Bool.eq_iff_iff.mpr (peakTest_iff p l h)

theorem peakTest_sound {p : Rect} {l h : ℚ} (hp : peakTest p l h = true) :
    Four.peakTest p l h = true :=
  (peakTest_iff p l h).mp hp

theorem peakTestAt_sound {p : Rect} {l h : ℚ} {k : ℕ} (hp : peakTestAt p l h k = true) :
    Four.peakTest p l h = true := by
  unfold peakTestAt at hp
  simpa only [Q.val_ofRat] using test_sound hp

end FourFast
end Segments
