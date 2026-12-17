import Rays
import Peel

/-! Exactly two ways to end a blank approach, independent of a and b.
All tape equalities below concern the protected rays only. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Peel
open Lift FreeTurn Reachability
variable {m : Nat}
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
def t0 (d : Split m) := prior d
def t1 (d : Split m) := four (t0 d) (0, 0) (0, 1) (-1, 1) (-1, 0) (m)
def t2 (d : Split m) := erase (t1 d) (-1, 0) 1
def t3 (d : Split m) := erase (t2 d) (-1, -1) 1
def t4 (d : Split m) := erase (t3 d) (-2, -1) 1
def t5 (d : Split m) := erase (t4 d) (-2, -2) 1
def t6 (d : Split m) := four (t5 d) (-2, -2) (-2, -3) (-1, -3) (-1, -2) (m-1)
def t7 (d : Split m) := erase (t6 d) (-1, -2) 1
def t8 (d : Split m) := four (t7 d) (-1, -2) (0, -2) (0, -1) (-1, -1) (m-1)
def t9 (d : Split m) := erase (t8 d) (-1, -1) 1
def t10 (d : Split m) := erase (t9 d) (0, -1) 1
def t11 (d : Split m) := erase (t10 d) (0, -2) 1
def t12 (d : Split m) := erase (t11 d) (1, -2) 1
def t13 (d : Split m) := erase (t12 d) (1, -3) 1
def t14 (d : Split m) := erase (t13 d) (2, -3) 1
def t15 (d : Split m) := erase (t14 d) (2, -2) 1
def t16 (d : Split m) := four (t15 d) (2, -2) (2, -1) (1, -1) (1, -2) (m)
def t17 (d : Split m) := erase (t16 d) (1, -2) 1
def t18 (d : Split m) := erase (t17 d) (1, -3) 1
def t19 (d : Split m) := erase (t18 d) (0, -3) 1
def t20 (d : Split m) := erase (t19 d) (0, -4) 1
def t21 (d : Split m) := erase (t20 d) (-1, -4) 1
def t22 (d : Split m) := erase (t21 d) (-1, -3) 1
def t23 (d : Split m) := four (t22 d) (-1, -3) (-1, -2) (-2, -2) (-2, -3) (2)
def t24 (d : Split m) := erase (t23 d) (-2, -3) 1
def t25 (d : Split m) := erase (t24 d) (-2, -4) 1
def t26 (d : Split m) := erase (t25 d) (-3, -4) 1
def s14 (d : Split m) := erase (t13 d) (2, -3) 1

theorem short (d : Split m) (hc : d.c < m) :
    Pull m ((0,0),.east) (prior d) ((2,-3),.north) (s14 d) (12*(m+2)-21) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h1 := loops (m:=m) (a:=((0,0),.east)) (b:=((0,1),.north)) (c:=((-1,1),.west)) (d:=((-1,0),.south)) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (t0 d) (m)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t0, value3]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t0, value2]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t0, value1]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t0, value0]; apply avoid <;> (try unfold limit) <;> omega)
  have h2 := one (m:=m) ((-1,0),.north) (t1 d) .right (by decide)
    (by simp [t1, t0, value0, four]; apply right 0 <;> (try unfold limit) <;> omega)
  have h3 := one (m:=m) ((-1,-1),.east) (t2 d) .left (by decide)
    (by simp [t2, t1, t0, value4, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
  have h4 := one (m:=m) ((-2,-1),.north) (t3 d) .right (by decide)
    (by simp [t3, t2, t1, t0, value5, four, erase]; apply right 1 <;> (try unfold limit) <;> omega)
  have h5 := one (m:=m) ((-2,-2),.west) (t4 d) .right (by decide)
    (by simp [t4, t3, t2, t1, t0, value6, four, erase]; apply right 2 <;> (try unfold limit) <;> omega)
  have h6 := loops (m:=m) (a:=((-2,-2),.west)) (b:=((-2,-3),.south)) (c:=((-1,-3),.east)) (d:=((-1,-2),.north)) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (t5 d) (m-1)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t5, t4, t3, t2, t1, t0, value6, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t5, t4, t3, t2, t1, t0, value9, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t5, t4, t3, t2, t1, t0, value8, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t5, t4, t3, t2, t1, t0, value7, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
  have h7 := one (m:=m) ((-1,-2),.south) (t6 d) .right (by decide)
    (by simp [t6, t5, t4, t3, t2, t1, t0, value7, four, erase]; apply right 1 <;> (try unfold limit) <;> omega)
  have h8 := loops (m:=m) (a:=((-1,-2),.south)) (b:=((0,-2),.east)) (c:=((0,-1),.north)) (d:=((-1,-1),.west)) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (t7 d) (m-1)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t7, t6, t5, t4, t3, t2, t1, t0, value7, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t7, t6, t5, t4, t3, t2, t1, t0, value11, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t7, t6, t5, t4, t3, t2, t1, t0, value10, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t7, t6, t5, t4, t3, t2, t1, t0, value4, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
  have h9 := one (m:=m) ((-1,-1),.west) (t8 d) .left (by decide)
    (by simp [t8, t7, t6, t5, t4, t3, t2, t1, t0, value4, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
  have h10 := one (m:=m) ((0,-1),.north) (t9 d) .left (by decide)
    (by simp [t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value10, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
  have h11 := one (m:=m) ((0,-2),.west) (t10 d) .right (by decide)
    (by simp [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value11, four, erase]; apply right 0 <;> (try unfold limit) <;> omega)
  have h12 := one (m:=m) ((1,-2),.north) (t11 d) .left (by decide)
    (by simp [t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value12, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
  have h13 := one (m:=m) ((1,-3),.west) (t12 d) .right (by decide)
    (by simp [t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value13, four, erase]; apply right 1 <;> (try unfold limit) <;> omega)
  have h14 := one (m:=m) ((2,-3),.north) (t13 d) .left (by decide)
    (by simp [t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value14, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
  have h := (join (join (join (join (join (join (join (join (join (join (join (join (join (join (refl m ((0,0),.east) (t0 d)) h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14)
  rw [show 12*(m+2)-21 = 0+4*(m)+1+1+1+1+4*(m-1)+1+4*(m-1)+1+1+1+1+1+1 by omega]
  exact h

theorem long (d : Split m) (hc : d.c = m) :
    Pull m ((0,0),.east) (prior d) ((-3,-4),.north) (t26 d) (16*(m+2)-11) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h1 := loops (m:=m) (a:=((0,0),.east)) (b:=((0,1),.north)) (c:=((-1,1),.west)) (d:=((-1,0),.south)) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (t0 d) (m)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t0, value3]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t0, value2]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t0, value1]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t0, value0]; apply avoid <;> (try unfold limit) <;> omega)
  have h2 := one (m:=m) ((-1,0),.north) (t1 d) .right (by decide)
    (by simp [t1, t0, value0, four]; apply right 0 <;> (try unfold limit) <;> omega)
  have h3 := one (m:=m) ((-1,-1),.east) (t2 d) .left (by decide)
    (by simp [t2, t1, t0, value4, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
  have h4 := one (m:=m) ((-2,-1),.north) (t3 d) .right (by decide)
    (by simp [t3, t2, t1, t0, value5, four, erase]; apply right 1 <;> (try unfold limit) <;> omega)
  have h5 := one (m:=m) ((-2,-2),.west) (t4 d) .right (by decide)
    (by simp [t4, t3, t2, t1, t0, value6, four, erase]; apply right 2 <;> (try unfold limit) <;> omega)
  have h6 := loops (m:=m) (a:=((-2,-2),.west)) (b:=((-2,-3),.south)) (c:=((-1,-3),.east)) (d:=((-1,-2),.north)) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (t5 d) (m-1)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t5, t4, t3, t2, t1, t0, value6, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t5, t4, t3, t2, t1, t0, value9, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t5, t4, t3, t2, t1, t0, value8, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t5, t4, t3, t2, t1, t0, value7, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
  have h7 := one (m:=m) ((-1,-2),.south) (t6 d) .right (by decide)
    (by simp [t6, t5, t4, t3, t2, t1, t0, value7, four, erase]; apply right 1 <;> (try unfold limit) <;> omega)
  have h8 := loops (m:=m) (a:=((-1,-2),.south)) (b:=((0,-2),.east)) (c:=((0,-1),.north)) (d:=((-1,-1),.west)) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (t7 d) (m-1)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t7, t6, t5, t4, t3, t2, t1, t0, value7, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t7, t6, t5, t4, t3, t2, t1, t0, value11, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t7, t6, t5, t4, t3, t2, t1, t0, value10, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t7, t6, t5, t4, t3, t2, t1, t0, value4, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
  have h9 := one (m:=m) ((-1,-1),.west) (t8 d) .left (by decide)
    (by simp [t8, t7, t6, t5, t4, t3, t2, t1, t0, value4, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
  have h10 := one (m:=m) ((0,-1),.north) (t9 d) .left (by decide)
    (by simp [t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value10, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
  have h11 := one (m:=m) ((0,-2),.west) (t10 d) .right (by decide)
    (by simp [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value11, four, erase]; apply right 0 <;> (try unfold limit) <;> omega)
  have h12 := one (m:=m) ((1,-2),.north) (t11 d) .left (by decide)
    (by simp [t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value12, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
  have h13 := one (m:=m) ((1,-3),.west) (t12 d) .right (by decide)
    (by simp [t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value13, four, erase]; apply right 1 <;> (try unfold limit) <;> omega)
  have h14 := one (m:=m) ((2,-3),.south) (t13 d) .right (by decide)
    (by simp [t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value14, four, erase]; apply right 0 <;> (try unfold limit) <;> omega)
  have h15 := one (m:=m) ((2,-2),.east) (t14 d) .right (by decide)
    (by simp [t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value15, four, erase]; apply right 0 <;> (try unfold limit) <;> omega)
  have h16 := loops (m:=m) (a:=((2,-2),.east)) (b:=((2,-1),.north)) (c:=((1,-1),.west)) (d:=((1,-2),.south)) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (t15 d) (m)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value15, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value17, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value16, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value12, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
  have h17 := one (m:=m) ((1,-2),.north) (t16 d) .right (by decide)
    (by simp [t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value12, four, erase]; apply right 0 <;> (try unfold limit) <;> omega)
  have h18 := one (m:=m) ((1,-3),.east) (t17 d) .left (by decide)
    (by simp [t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value13, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
  have h19 := one (m:=m) ((0,-3),.north) (t18 d) .right (by decide)
    (by simp [t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value18, four, erase]; apply right 1 <;> (try unfold limit) <;> omega)
  have h20 := one (m:=m) ((0,-4),.east) (t19 d) .left (by decide)
    (by simp [t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value19, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
  have h21 := one (m:=m) ((-1,-4),.south) (t20 d) .left (by decide)
    (by simp [t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value20, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
  have h22 := one (m:=m) ((-1,-3),.east) (t21 d) .right (by decide)
    (by simp [t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value8, four, erase]; apply right 1 <;> (try unfold limit) <;> omega)
  have h23 := loops (m:=m) (a:=((-1,-3),.east)) (b:=((-1,-2),.north)) (c:=((-2,-2),.west)) (d:=((-2,-3),.south)) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (t22 d) (2)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value8, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value7, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value6, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro i hi; simp [t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value9, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
  have h24 := one (m:=m) ((-2,-3),.north) (t23 d) .right (by decide)
    (by simp [t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value9, four, erase]; apply right 2 <;> (try unfold limit) <;> omega)
  have h25 := one (m:=m) ((-2,-4),.east) (t24 d) .left (by decide)
    (by simp [t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value21, four, erase]; apply avoid <;> (try unfold limit) <;> omega)
  have h26 := one (m:=m) ((-3,-4),.north) (t25 d) .right (by decide)
    (by simp [t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, value22, four, erase]; apply right 4 <;> (try unfold limit) <;> omega)
  have h := (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (refl m ((0,0),.east) (t0 d)) h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15) h16) h17) h18) h19) h20) h21) h22) h23) h24) h25) h26)
  rw [show 16*(m+2)-11 = 0+4*(m)+1+1+1+1+4*(m-1)+1+4*(m-1)+1+1+1+1+1+1+1+4*(m)+1+1+1+1+1+1+4*(2)+1+1+1 by omega]
  exact h

def approach (d : Split m) : Pose := if d.c < m then ((2,-3),.north) else ((-3,-4),.north)
def earlier (d : Split m) := if d.c < m then s14 d else t26 d
def delay (d : Split m) := if d.c < m then 12*(m+2)-21 else 16*(m+2)-11

theorem two_gates (d : Split m) (w : Word) (F : Frame) (T : Nat) (c : Compatible m w) :
    RawEntry w d T F ↔ ∃ U, T = U+delay d ∧ Site w F U (approach d) (earlier d) := by
  have r : RawEntry w d T F ↔ Site w F T ((0,0),.east) (prior d) :=
    ⟨fun h => ⟨h.cell,h.face,h.visits⟩,fun h => ⟨h.cell,h.face,h.visits⟩⟩
  rw [r]
  unfold approach earlier delay
  split
  · next h => exact (short d h w F T c).1
  · next h => exact (long d (by have := d.cc;omega) w F T c).1

theorem protected_tail {d : Split m} {w : Word} {F : Frame} {T : Nat}
    (h : RawEntry w d T F) (c : Compatible m w) :
    ∀ i < T, T ≤ i+delay d → FreeTurn.count w (orbit w i).cell i < limit m := by
  have e : Site w F T ((0,0),.east) (prior d) := ⟨h.cell,h.face,h.visits⟩
  unfold delay
  split
  · next hc => exact (short d hc w F T c).2 e
  · next hc => exact (long d (by have := d.cc;omega) w F T c).2 e

theorem realise (d : Split m) (w : Word) :
    (∃ T F, AlignedWalk w d T F) ↔
      Compatible m w ∧ ∃ U F, Site w F U (approach d) (earlier d) := by
  rw [characterisation]
  constructor
  · rintro ⟨c,T,F,e⟩
    obtain ⟨U,_,s⟩ := (two_gates d w F T c).mp e
    exact ⟨c,U,F,s⟩
  · rintro ⟨c,U,F,s⟩
    exact ⟨c,U+delay d,F,(two_gates _ _ _ _ c).mpr ⟨U,rfl,s⟩⟩

#print axioms short
#print axioms long
#print axioms two_gates
#print axioms protected_tail
#print axioms realise
end TurmiteLean.Highways.SingleRight.Second.Atlas.Peel
