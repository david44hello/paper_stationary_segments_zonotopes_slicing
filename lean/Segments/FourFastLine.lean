-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FourLine
public import Segments.FourTile
public import Segments.FastCap

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false

-- Signed decimal rounding and the line and loss bounds in Section 9.
namespace FourFast
open Fast Subdivision

/-- Signed rounding is needed even before the test for a nonnegative intercept.
The two fields represent the positive and negative parts of the integer. -/
def down11 (x : Q) : Q :=
  ⟨x.down 100000000000, (-x).upNat 100000000000, 100000000000, by decide⟩

def ceil11 (x : Q) : Q :=
  ⟨x.upNat 100000000000, (-x).down 100000000000, 100000000000, by decide⟩

private theorem signed_parts (i : ℤ) : (i.toNat : ℚ) - (-i).toNat = i := by
  exact_mod_cast Int.toNat_sub_toNat_neg i

@[simp] theorem val_down11 (x : Q) : (down11 x).val = FourLine.down11 x.val := by
  change ((x.down 100000000000 : ℚ) - (-x).upNat 100000000000) / (↑(100000000000:ℕ)) = _
  rw [Q.down_eq, Q.upNat_eq, Q.val_neg, mul_neg, ← Int.floor_toNat, ← Int.ceil_toNat,
    Int.ceil_neg, signed_parts, FourLine.down11]
  norm_num

@[simp] theorem val_ceil11 (x : Q) : (ceil11 x).val = FourLine.ceil11 x.val := by
  change ((x.upNat 100000000000 : ℚ) - (-x).down 100000000000) / (↑(100000000000:ℕ)) = _
  rw [Q.upNat_eq, Q.down_eq, Q.val_neg, mul_neg, ← Int.ceil_toNat, ← Int.floor_toNat,
    Int.floor_neg, signed_parts, FourLine.ceil11]
  norm_num

variable (p : Rect)

/-- These expressions depend on the outer rectangle only. -/
def endpoints := Fast.ends 3 p.a p.b
def zl : Q := (3/5 : Q).sq * (endpoints p).vl
def zu : Q := (3/5 : Q).sq * (endpoints p).vu
def tl : Q := max 0 ((endpoints p).xl * Q.ofRat p.l * (zl p).plus 1 - zu p)
def tu : Q := min 1 ((endpoints p).xu * Q.ofRat p.m * (zu p).plus 1 - zl p)
def ul : Q := (1 - tu p) / (zu p).plus 1
def uu : Q := (1 - tl p) / (zl p).plus 1

theorem endpoints_eq : endsVal (endpoints p) = Four.ends p := val_ends _ _ _

@[simp] theorem val_xu : (endpoints p).xu.val = (Four.ends p).xu :=
  congrArg Primary.Ends.xu (endpoints_eq p)

@[simp] theorem val_Wu : (endpoints p).Wu.val = (Four.ends p).Wu :=
  congrArg Primary.Ends.Wu (endpoints_eq p)

@[simp] theorem val_zl : (zl p).val = Four.zl p := by
  have hv : (endpoints p).vl.val = (Four.ends p).vl := congrArg Primary.Ends.vl (endpoints_eq p)
  simp [zl, Four.zl, hv]

@[simp] theorem val_zu : (zu p).val = Four.zu p := by
  have hv : (endpoints p).vu.val = (Four.ends p).vu := congrArg Primary.Ends.vu (endpoints_eq p)
  simp [zu, Four.zu, hv]

@[simp] theorem val_tl : (tl p).val = Four.tl p := by
  have hx : (endpoints p).xl.val = (Four.ends p).xl := congrArg Primary.Ends.xl (endpoints_eq p)
  simp [tl, Four.tl, hx]

@[simp] theorem val_tu : (tu p).val = Four.tu p := by
  simp [tu, Four.tu]

@[simp] theorem val_ul : (ul p).val = Four.ul p := by
  simp [ul, Four.ul]

@[simp] theorem val_uu : (uu p).val = Four.uu p := by
  simp [uu, Four.uu]

variable (l : Q)

def delta : Q := min (11 / 40) ((l - 2 / 5) / (6 * (3 / 5)))
def B : Q := 2 / 5 + 3 / 5 * delta l

def Ehi : Q :=
  let m := ceil11 (Q.ofRat (Cap.mq 3 p.b))
  let n := down11 (Q.ofRat (Cap.mq 3 p.a))
  let t := delta l
  ceil11 (m.scale 9 * (3 / 5)^3 * t^4 *
    (17593474747593 / 6250000000000 + (-9803312712597) / 10000000000000 * (n * t) +
      812741225539 / 5000000000000 * (m * t).sq))

def Alo : Q :=
  (endpoints p).F3l - 1 - (3 / 5 : Q).sq * Fast.ceil10 (Q.ofRat (Cap.vq 3 p.a))

def A : Q :=
  let a := Alo p - Ehi p l
  let ratio := fun z : Q => a / (B l * z.plus 1)
  down11 (min (ratio (zl p)) (ratio (zu p)))

def slope : Q := 3 - 1 / B l - A p l

def coeff : Q :=
  4 / 5 * (endpoints p).F5l - (B l).sq.scale 4 * ((endpoints p).F3u + (Ehi p l).scale 2)

def F : Q :=
  let f := fun u : Q => u.scale 4 * (B l).sq + u.sq * coeff p l
  min (3 / 2) (max 0 (down11 (min (f (ul p)) (f (uu p)))))

@[simp] theorem val_delta : (delta l).val = FourLine.δ l.val := by
  simp [delta, FourLine.δ]

@[simp] theorem val_B : (B l).val = FourLine.B l.val := by
  simp [B, FourLine.B]

@[simp] theorem val_Ehi : (Ehi p l).val = FourLine.Ehi p.a p.b l.val := by
  simp [Ehi, FourLine.Ehi, FourLine.mHi, FourLine.mLo,
    show (10:ℚ)^13 = 10000000000000 by norm_num,
    show 5*(10:ℚ)^12 = 5000000000000 by norm_num]

@[simp] theorem val_Alo : (Alo p).val = FourLine.Alo p.a p.b := by
  have hf : (endpoints p).F3l.val = (Four.ends p).F3l := congrArg Primary.Ends.F3l (endpoints_eq p)
  simp [Alo, hf, FourLine.Alo, Four.ends]

@[simp] theorem val_A : (A p l).val = FourLine.A p.a p.b l.val := by
  simp [A, FourLine.A, Four.zl, Four.zu, Four.ends]

@[simp] theorem val_slope : (slope p l).val = FourLine.slope p.a p.b l.val := by
  simp [slope, FourLine.slope]

@[simp] theorem val_coeff : (coeff p l).val = FourLine.coeff p.a p.b l.val := by
  have hf : (endpoints p).F5l.val = (Four.ends p).F5l := congrArg Primary.Ends.F5l (endpoints_eq p)
  have hg : (endpoints p).F3u.val = (Four.ends p).F3u := congrArg Primary.Ends.F3u (endpoints_eq p)
  simp [coeff, hf, hg, FourLine.coeff, Four.ends]

@[simp] theorem val_F :
    (F p l).val = FourLine.F p.a p.b l.val (Four.ul p) (Four.uu p) := by
  simp [F, FourLine.F, FourLine.Fraw]

end FourFast
end Segments
