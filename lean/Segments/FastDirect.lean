-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FourBasic
public import Segments.FastCuts

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

set_option autoImplicit false

namespace Fast

def bracket4 (d : Box.Data Q) (r : Q) : Q :=
  Q.sq (Llo d)/3 + d.xlo*(Llo d)^3/27 - (1+d.xhi*Lhi d/3)*Splus d/2 -
    d.xhi*Splus d*r/3

def lower4 (d : Box.Data Q) (r : Q) : Q :=
  let B := bracket4 d r
  (d.β-1)*Y0 d + d.ulo*d.e - d.yhi*Lhi d + min (d.ulo*B) (d.uhi*B)

def direct (d : Box.Data Q) : Bool :=
  d.ulo.positive && Q.lt (d.xhi*up (2*Splus d/3)) (1+d.xlo*Llo d/3) &&
    (lower4 d (up (Splus d/6))).positive

theorem val_lower4 (d : Box.Data Q) (r : Q) :
    (lower4 d r).val = FourProduct.lower (boxVal d) r.val := by
  simp [lower4,bracket4,FourProduct.lower,FourProduct.bracket,boxVal,Y0,Llo,Lhi,
    Box.Data.Y0,Box.Data.Llo,Box.Data.Lhi]

theorem direct_correct (d : Box.Data Q) (hh : (boxVal d).h = 3) :
    direct d = true ↔ FourProduct.Supplement (boxVal d) := by
  simp only [direct,Bool.and_eq_true,Q.positive_iff,Q.lt_iff,val_lower4,val_up,
    FourProduct.Supplement,hh,true_and]
  simp [Llo,Box.Data.Llo,boxVal,and_assoc]

def basic (p : Subdivision.Rect) : Bool :=
  let a := setup 3 p.a p.b
  let l := Q.ofRat p.l
  let u := Q.ofRat p.m
  let d := box a l u
  admissible a && (impossible a l u || allowed a l u && (accept d || direct d))

theorem basic_iff (p : Subdivision.Rect) : basic p = true ↔ Four.basicTest p := by
  let a := setup 3 p.a p.b
  let l := Q.ofRat p.l
  let u := Q.ofRat p.m
  have he : (boxVal (box a l u)).h = 3 := by
    rw [val_box]
    change (bandVal a).n-1 = 3
    unfold a
    rw [val_setup]
    norm_num [Primary.Ends.convert]
  have hd := direct_correct _ he
  unfold a l u at hd
  simp only [basic,Bool.and_eq_true,Bool.or_eq_true,hd,admissible_iff,
    impossible_iff,allowed_iff,accept_iff,val_box,val_setup,Q.val_ofRat]
  rfl

end Fast

end Segments
