import Conservation

/-! Load an initially empty protected region with 33 groups of trips. -/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Boundary.Ports01
open Lift FreeTurn Reachability Peel
variable {m k j : Nat} {p q r s : Pose} {f g u : Tape}
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
def b0 (_d : Split m) : Tape := fun _ => 0
def b1 (d : Split m) : Tape := put (b0 d) (-5,0) (m)

def group1 (d : Split m) : List Leg := List.replicate (m) ⟨((-5,0),.north),((-6,0),.west),1⟩
theorem load1 (d : Split m) (hc : d.c < m) : Build m (b0 d) (group1 d) (b1 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-5,0),.north) (b0 d) (m) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b2 (d : Split m) : Tape := put (b1 d) (-4,-3) (m)

def group2 (d : Split m) : List Leg := List.replicate (m) ⟨((-4,-3),.north),((-5,-3),.west),1⟩
theorem load2 (d : Split m) (hc : d.c < m) : Build m (b1 d) (group2 d) (b2 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-4,-3),.north) (b1 d) (m) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b3 (d : Split m) : Tape := put (b2 d) (-2,-5) (m)

def group3 (d : Split m) : List Leg := List.replicate (m) ⟨((-2,-5),.north),((-3,-5),.west),1⟩
theorem load3 (d : Split m) (hc : d.c < m) : Build m (b2 d) (group3 d) (b3 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-2,-5),.north) (b2 d) (m) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b4 (d : Split m) : Tape := put (b3 d) (-1,-5) (1)

def group4 (d : Split m) : List Leg := List.replicate (1) ⟨((-1,-5),.west),((-1,-6),.south),1⟩
theorem load4 (d : Split m) (hc : d.c < m) : Build m (b3 d) (group4 d) (b4 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-1,-5),.west) (b3 d) (1) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b5 (d : Split m) : Tape := put (b4 d) (0,-4) (m)

def group5 (d : Split m) : List Leg := List.replicate (m) ⟨((0,-4),.west),((0,-5),.south),1⟩
theorem load5 (d : Split m) (hc : d.c < m) : Build m (b4 d) (group5 d) (b5 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((0,-4),.west) (b4 d) (m) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b6 (d : Split m) : Tape := put (b5 d) (-4,-3) (1)
def b7 (d : Split m) : Tape := quad (b6 d) ((-3,-3),.east) ((-3,-2),.north) ((-4,-2),.west) ((-4,-3),.south) (m)
def b8 (d : Split m) : Tape := put (b7 d) (-3,-3) (1)
def b9 (d : Split m) : Tape := quad (b8 d) ((-3,-4),.south) ((-2,-4),.east) ((-2,-3),.north) ((-3,-3),.west) (m)
def b10 (d : Split m) : Tape := put (b9 d) (-3,-4) (1)

def group6 (d : Split m) : List Leg := [⟨((-4,-3),.north),((-4,-4),.west),1+4*(m)+1+4*(m)+1⟩]
theorem load6 (d : Split m) (hc : d.c < m) : Build m (b5 d) (group6 d) (b10 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-4,-3),.north) (b5 d) .right (by decide)
    (by simp [b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h1 := cycles m ((-3,-3),.east) ((-3,-2),.north) ((-4,-2),.west) ((-4,-3),.south) (b6 d) (m) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-3,-3),.east) (b7 d) .right (by decide)
    (by simp [b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h3 := cycles m ((-3,-4),.south) ((-2,-4),.east) ((-2,-3),.north) ((-3,-3),.west) (b8 d) (m) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-3,-4),.south) (b9 d) .right (by decide)
    (by simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((((h0.seq h1).seq h2).seq h3).seq h4)

def b11 (d : Split m) : Tape := put (b10 d) (-4,-3) (1)

def group7 (d : Split m) : List Leg := List.replicate (1) ⟨((-4,-3),.north),((-5,-3),.west),1⟩
theorem load7 (d : Split m) (hc : d.c < m) : Build m (b10 d) (group7 d) (b11 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-4,-3),.north) (b10 d) (1) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b12 (d : Split m) : Tape := put (b11 d) (-3,-4) (m+1)

def group8 (d : Split m) : List Leg := List.replicate (m+1) ⟨((-3,-4),.north),((-4,-4),.west),1⟩
theorem load8 (d : Split m) (hc : d.c < m) : Build m (b11 d) (group8 d) (b12 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-3,-4),.north) (b11 d) (m+1) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b13 (d : Split m) : Tape := put (b12 d) (-4,-3) (1)
def b14 (d : Split m) : Tape := put (b13 d) (-3,-3) (1)
def b15 (d : Split m) : Tape := put (b14 d) (-3,-2) (1)
def b16 (d : Split m) : Tape := quad (b15 d) ((-2,-2),.east) ((-2,-1),.north) ((-3,-1),.west) ((-3,-2),.south) (m)
def b17 (d : Split m) : Tape := put (b16 d) (-2,-2) (1)
def b18 (d : Split m) : Tape := put (b17 d) (-2,-3) (1)
def b19 (d : Split m) : Tape := put (b18 d) (-3,-3) (1)
def b20 (d : Split m) : Tape := put (b19 d) (-3,-2) (1)
def b21 (d : Split m) : Tape := put (b20 d) (-4,-2) (1)
def b22 (d : Split m) : Tape := put (b21 d) (-4,-1) (1)

def group9 (d : Split m) : List Leg := [⟨((-4,-3),.north),((-5,-1),.west),1+1+1+4*(m)+1+1+1+1+1+1⟩]
theorem load9 (d : Split m) (hc : d.c < m) : Build m (b12 d) (group9 d) (b22 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-4,-3),.north) (b12 d) .right (by decide)
    (by simp [b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h1 := Run.step (m:=m) ((-3,-3),.east) (b13 d) .left (by decide)
    (by simp [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-3,-2),.north) (b14 d) .right (by decide)
    (by simp [b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h3 := cycles m ((-2,-2),.east) ((-2,-1),.north) ((-3,-1),.west) ((-3,-2),.south) (b15 d) (m) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-2,-2),.east) (b16 d) .right (by decide)
    (by simp [b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h5 := Run.step (m:=m) ((-2,-3),.south) (b17 d) .right (by decide)
    (by simp [b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h6 := Run.step (m:=m) ((-3,-3),.west) (b18 d) .right (by decide)
    (by simp [b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h7 := Run.step (m:=m) ((-3,-2),.north) (b19 d) .left (by decide)
    (by simp [b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h8 := Run.step (m:=m) ((-4,-2),.west) (b20 d) .right (by decide)
    (by simp [b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h9 := Run.step (m:=m) ((-4,-1),.north) (b21 d) .left (by decide)
    (by simp [b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) (((((((((h0.seq h1).seq h2).seq h3).seq h4).seq h5).seq h6).seq h7).seq h8).seq h9)

def b23 (d : Split m) : Tape := put (b22 d) (-4,-3) (d.a+2)

def group10 (d : Split m) : List Leg := List.replicate (d.a+2) ⟨((-4,-3),.north),((-5,-3),.west),1⟩
theorem load10 (d : Split m) (hc : d.c < m) : Build m (b22 d) (group10 d) (b23 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-4,-3),.north) (b22 d) (d.a+2) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b24 (d : Split m) : Tape := put (put (b23 d) (-4,-2) (m-1)) (-4,-1) (m-1)

def group11 (d : Split m) : List Leg := List.replicate (m-1) ⟨((-4,-2),.east),((-5,-1),.west),2⟩
theorem load11 (d : Split m) (hc : d.c < m) : Build m (b23 d) (group11 d) (b24 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := doubles m ((-4,-2),.east) ((-4,-1),.north) (b23 d) (m-1) (by decide) (by decide) rfl (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b25 (d : Split m) : Tape := put (b24 d) (-2,-5) (1)
def b26 (d : Split m) : Tape := put (b25 d) (-1,-5) (1)
def b27 (d : Split m) : Tape := put (b26 d) (-1,-4) (1)
def b28 (d : Split m) : Tape := put (b27 d) (-2,-4) (1)
def b29 (d : Split m) : Tape := put (b28 d) (-2,-3) (1)
def b30 (d : Split m) : Tape := put (b29 d) (-3,-3) (1)
def b31 (d : Split m) : Tape := put (b30 d) (-3,-4) (1)

def group12 (d : Split m) : List Leg := [⟨((-2,-5),.north),((-4,-4),.west),1+1+1+1+1+1+1⟩]
theorem load12 (d : Split m) (hc : d.c < m) : Build m (b24 d) (group12 d) (b31 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-2,-5),.north) (b24 d) .right (by decide)
    (by simp [b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h1 := Run.step (m:=m) ((-1,-5),.east) (b25 d) .left (by decide)
    (by simp [b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-1,-4),.north) (b26 d) .left (by decide)
    (by simp [b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h3 := Run.step (m:=m) ((-2,-4),.west) (b27 d) .right (by decide)
    (by simp [b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-2,-3),.north) (b28 d) .left (by decide)
    (by simp [b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h5 := Run.step (m:=m) ((-3,-3),.west) (b29 d) .left (by decide)
    (by simp [b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h6 := Run.step (m:=m) ((-3,-4),.south) (b30 d) .right (by decide)
    (by simp [b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((((((h0.seq h1).seq h2).seq h3).seq h4).seq h5).seq h6)

def b32 (d : Split m) : Tape := put (b31 d) (-3,-4) (m+1)

def group13 (d : Split m) : List Leg := List.replicate (m+1) ⟨((-3,-4),.north),((-4,-4),.west),1⟩
theorem load13 (d : Split m) (hc : d.c < m) : Build m (b31 d) (group13 d) (b32 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-3,-4),.north) (b31 d) (m+1) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b33 (d : Split m) : Tape := put (b32 d) (-2,-5) (2)

def group14 (d : Split m) : List Leg := List.replicate (2) ⟨((-2,-5),.north),((-3,-5),.west),1⟩
theorem load14 (d : Split m) (hc : d.c < m) : Build m (b32 d) (group14 d) (b33 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-2,-5),.north) (b32 d) (2) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b34 (d : Split m) : Tape := put (b33 d) (0,-4) (1)
def b35 (d : Split m) : Tape := quad (b34 d) ((0,-3),.north) ((-1,-3),.west) ((-1,-4),.south) ((0,-4),.east) (m-1)
def b36 (d : Split m) : Tape := put (b35 d) (0,-3) (1)
def b37 (d : Split m) : Tape := put (b36 d) (-1,-3) (1)
def b38 (d : Split m) : Tape := put (b37 d) (-1,-4) (1)
def b39 (d : Split m) : Tape := quad (b38 d) ((-2,-4),.west) ((-2,-5),.south) ((-1,-5),.east) ((-1,-4),.north) (m-2)
def b40 (d : Split m) : Tape := put (b39 d) (-2,-4) (1)
def b41 (d : Split m) : Tape := put (b40 d) (-2,-5) (1)
def b42 (d : Split m) : Tape := put (b41 d) (-1,-5) (1)

def group15 (d : Split m) : List Leg := [⟨((0,-4),.west),((-1,-6),.south),1+4*(m-1)+1+1+1+4*(m-2)+1+1+1⟩]
theorem load15 (d : Split m) (hc : d.c < m) : Build m (b33 d) (group15 d) (b42 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((0,-4),.west) (b33 d) .right (by decide)
    (by simp [b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h1 := cycles m ((0,-3),.north) ((-1,-3),.west) ((-1,-4),.south) ((0,-4),.east) (b34 d) (m-1) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((0,-3),.north) (b35 d) .left (by decide)
    (by simp [b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h3 := Run.step (m:=m) ((-1,-3),.west) (b36 d) .left (by decide)
    (by simp [b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-1,-4),.south) (b37 d) .right (by decide)
    (by simp [b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h5 := cycles m ((-2,-4),.west) ((-2,-5),.south) ((-1,-5),.east) ((-1,-4),.north) (b38 d) (m-2) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h6 := Run.step (m:=m) ((-2,-4),.west) (b39 d) .left (by decide)
    (by simp [b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h7 := Run.step (m:=m) ((-2,-5),.south) (b40 d) .left (by decide)
    (by simp [b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h8 := Run.step (m:=m) ((-1,-5),.east) (b41 d) .right (by decide)
    (by simp [b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((((((((h0.seq h1).seq h2).seq h3).seq h4).seq h5).seq h6).seq h7).seq h8)

def b43 (d : Split m) : Tape := put (b42 d) (0,-4) (1)

def group16 (d : Split m) : List Leg := List.replicate (1) ⟨((0,-4),.west),((0,-5),.south),1⟩
theorem load16 (d : Split m) (hc : d.c < m) : Build m (b42 d) (group16 d) (b43 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((0,-4),.west) (b42 d) (1) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b44 (d : Split m) : Tape := put (b43 d) (-2,-5) (1)
def b45 (d : Split m) : Tape := quad (b44 d) ((-1,-5),.east) ((-1,-4),.north) ((-2,-4),.west) ((-2,-5),.south) (2)
def b46 (d : Split m) : Tape := put (b45 d) (-1,-5) (1)
def b47 (d : Split m) : Tape := put (b46 d) (-1,-4) (1)
def b48 (d : Split m) : Tape := put (b47 d) (-2,-4) (1)
def b49 (d : Split m) : Tape := put (b48 d) (-2,-3) (1)
def b50 (d : Split m) : Tape := put (b49 d) (-3,-3) (1)
def b51 (d : Split m) : Tape := put (b50 d) (-3,-4) (1)

def group17 (d : Split m) : List Leg := [⟨((-2,-5),.north),((-4,-4),.west),1+4*(2)+1+1+1+1+1+1⟩]
theorem load17 (d : Split m) (hc : d.c < m) : Build m (b43 d) (group17 d) (b51 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-2,-5),.north) (b43 d) .right (by decide)
    (by simp [b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h1 := cycles m ((-1,-5),.east) ((-1,-4),.north) ((-2,-4),.west) ((-2,-5),.south) (b44 d) (2) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-1,-5),.east) (b45 d) .left (by decide)
    (by simp [b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h3 := Run.step (m:=m) ((-1,-4),.north) (b46 d) .left (by decide)
    (by simp [b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-2,-4),.west) (b47 d) .right (by decide)
    (by simp [b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h5 := Run.step (m:=m) ((-2,-3),.north) (b48 d) .left (by decide)
    (by simp [b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h6 := Run.step (m:=m) ((-3,-3),.west) (b49 d) .left (by decide)
    (by simp [b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h7 := Run.step (m:=m) ((-3,-4),.south) (b50 d) .right (by decide)
    (by simp [b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 2 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) (((((((h0.seq h1).seq h2).seq h3).seq h4).seq h5).seq h6).seq h7)

def b52 (d : Split m) : Tape := put (b51 d) (-3,-4) (2)

def group18 (d : Split m) : List Leg := List.replicate (2) ⟨((-3,-4),.north),((-4,-4),.west),1⟩
theorem load18 (d : Split m) (hc : d.c < m) : Build m (b51 d) (group18 d) (b52 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-3,-4),.north) (b51 d) (2) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b53 (d : Split m) : Tape := put (b52 d) (-2,-5) (d.b)

def group19 (d : Split m) : List Leg := List.replicate (d.b) ⟨((-2,-5),.north),((-3,-5),.west),1⟩
theorem load19 (d : Split m) (hc : d.c < m) : Build m (b52 d) (group19 d) (b53 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-2,-5),.north) (b52 d) (d.b) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b54 (d : Split m) : Tape := put (b53 d) (-1,-5) (m-2)

def group20 (d : Split m) : List Leg := List.replicate (m-2) ⟨((-1,-5),.west),((-1,-6),.south),1⟩
theorem load20 (d : Split m) (hc : d.c < m) : Build m (b53 d) (group20 d) (b54 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-1,-5),.west) (b53 d) (m-2) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b55 (d : Split m) : Tape := put (b54 d) (-1,-5) (1)
def b56 (d : Split m) : Tape := put (b55 d) (-1,-4) (1)
def b57 (d : Split m) : Tape := put (b56 d) (0,-4) (1)
def b58 (d : Split m) : Tape := put (b57 d) (0,-3) (1)
def b59 (d : Split m) : Tape := quad (b58 d) ((1,-3),.east) ((1,-2),.north) ((0,-2),.west) ((0,-3),.south) (m)
def b60 (d : Split m) : Tape := put (b59 d) (1,-3) (1)

def group21 (d : Split m) : List Leg := [⟨((-1,-5),.west),((1,-4),.south),1+1+1+1+4*(m)+1⟩]
theorem load21 (d : Split m) (hc : d.c < m) : Build m (b54 d) (group21 d) (b60 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-1,-5),.west) (b54 d) .right (by decide)
    (by simp [b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h1 := Run.step (m:=m) ((-1,-4),.north) (b55 d) .right (by decide)
    (by simp [b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((0,-4),.east) (b56 d) .left (by decide)
    (by simp [b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h3 := Run.step (m:=m) ((0,-3),.north) (b57 d) .right (by decide)
    (by simp [b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h4 := cycles m ((1,-3),.east) ((1,-2),.north) ((0,-2),.west) ((0,-3),.south) (b58 d) (m) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h5 := Run.step (m:=m) ((1,-3),.east) (b59 d) .right (by decide)
    (by simp [b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) (((((h0.seq h1).seq h2).seq h3).seq h4).seq h5)

def b61 (d : Split m) : Tape := put (b60 d) (-1,-5) (1)

def group22 (d : Split m) : List Leg := List.replicate (1) ⟨((-1,-5),.west),((-1,-6),.south),1⟩
theorem load22 (d : Split m) (hc : d.c < m) : Build m (b60 d) (group22 d) (b61 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-1,-5),.west) (b60 d) (1) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b62 (d : Split m) : Tape := put (put (b61 d) (2,-3) (d.c)) (1,-3) (d.c)

def group23 (d : Split m) : List Leg := List.replicate (d.c) ⟨((2,-3),.north),((1,-4),.south),2⟩
theorem load23 (d : Split m) (hc : d.c < m) : Build m (b61 d) (group23 d) (b62 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := doubles m ((2,-3),.north) ((1,-3),.west) (b61 d) (d.c) (by decide) (by decide) rfl (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b63 (d : Split m) : Tape := put (b62 d) (0,-4) (1)
def b64 (d : Split m) : Tape := put (b63 d) (0,-3) (1)
def b65 (d : Split m) : Tape := put (b64 d) (-1,-3) (1)
def b66 (d : Split m) : Tape := quad (b65 d) ((-1,-2),.north) ((-2,-2),.west) ((-2,-3),.south) ((-1,-3),.east) (m-1)
def b67 (d : Split m) : Tape := put (b66 d) (-1,-2) (1)
def b68 (d : Split m) : Tape := put (b67 d) (-2,-2) (1)
def b69 (d : Split m) : Tape := put (b68 d) (-2,-3) (1)
def b70 (d : Split m) : Tape := quad (b69 d) ((-3,-3),.west) ((-3,-4),.south) ((-2,-4),.east) ((-2,-3),.north) (m-1)
def b71 (d : Split m) : Tape := put (b70 d) (-3,-3) (1)
def b72 (d : Split m) : Tape := put (b71 d) (-3,-2) (1)
def b73 (d : Split m) : Tape := put (b72 d) (-2,-2) (1)
def b74 (d : Split m) : Tape := put (b73 d) (-2,-1) (1)
def b75 (d : Split m) : Tape := quad (b74 d) ((-1,-1),.east) ((-1,0),.north) ((-2,0),.west) ((-2,-1),.south) (m)
def b76 (d : Split m) : Tape := put (b75 d) (-1,-1) (1)
def b77 (d : Split m) : Tape := put (b76 d) (-1,-2) (1)
def b78 (d : Split m) : Tape := put (b77 d) (-2,-2) (1)
def b79 (d : Split m) : Tape := put (b78 d) (-2,-1) (1)
def b80 (d : Split m) : Tape := put (b79 d) (-3,-1) (1)
def b81 (d : Split m) : Tape := put (b80 d) (-3,0) (1)
def b82 (d : Split m) : Tape := put (b81 d) (-4,0) (1)
def b83 (d : Split m) : Tape := put (b82 d) (-4,-1) (1)

def group24 (d : Split m) : List Leg := [⟨((0,-4),.west),((-5,-1),.west),1+1+1+4*(m-1)+1+1+1+4*(m-1)+1+1+1+1+4*(m)+1+1+1+1+1+1+1+1⟩]
theorem load24 (d : Split m) (hc : d.c < m) : Build m (b62 d) (group24 d) (b83 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((0,-4),.west) (b62 d) .right (by decide)
    (by simp [b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h1 := Run.step (m:=m) ((0,-3),.north) (b63 d) .left (by decide)
    (by simp [b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-1,-3),.west) (b64 d) .right (by decide)
    (by simp [b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h3 := cycles m ((-1,-2),.north) ((-2,-2),.west) ((-2,-3),.south) ((-1,-3),.east) (b65 d) (m-1) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-1,-2),.north) (b66 d) .left (by decide)
    (by simp [b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h5 := Run.step (m:=m) ((-2,-2),.west) (b67 d) .left (by decide)
    (by simp [b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h6 := Run.step (m:=m) ((-2,-3),.south) (b68 d) .right (by decide)
    (by simp [b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h7 := cycles m ((-3,-3),.west) ((-3,-4),.south) ((-2,-4),.east) ((-2,-3),.north) (b69 d) (m-1) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h8 := Run.step (m:=m) ((-3,-3),.west) (b70 d) .right (by decide)
    (by simp [b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 2 <;> (try unfold limit) <;> omega)
  have h9 := Run.step (m:=m) ((-3,-2),.north) (b71 d) .right (by decide)
    (by simp [b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h10 := Run.step (m:=m) ((-2,-2),.east) (b72 d) .left (by decide)
    (by simp [b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h11 := Run.step (m:=m) ((-2,-1),.north) (b73 d) .right (by decide)
    (by simp [b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h12 := cycles m ((-1,-1),.east) ((-1,0),.north) ((-2,0),.west) ((-2,-1),.south) (b74 d) (m) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h13 := Run.step (m:=m) ((-1,-1),.east) (b75 d) .right (by decide)
    (by simp [b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h14 := Run.step (m:=m) ((-1,-2),.south) (b76 d) .right (by decide)
    (by simp [b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h15 := Run.step (m:=m) ((-2,-2),.west) (b77 d) .right (by decide)
    (by simp [b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h16 := Run.step (m:=m) ((-2,-1),.north) (b78 d) .left (by decide)
    (by simp [b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h17 := Run.step (m:=m) ((-3,-1),.west) (b79 d) .right (by decide)
    (by simp [b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h18 := Run.step (m:=m) ((-3,0),.north) (b80 d) .left (by decide)
    (by simp [b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h19 := Run.step (m:=m) ((-4,0),.west) (b81 d) .left (by decide)
    (by simp [b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h20 := Run.step (m:=m) ((-4,-1),.south) (b82 d) .right (by decide)
    (by simp [b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((((((((((((((((((((h0.seq h1).seq h2).seq h3).seq h4).seq h5).seq h6).seq h7).seq h8).seq h9).seq h10).seq h11).seq h12).seq h13).seq h14).seq h15).seq h16).seq h17).seq h18).seq h19).seq h20)

def b84 (d : Split m) : Tape := put (put (b83 d) (-4,-2) (2)) (-4,-1) (2)

def group25 (d : Split m) : List Leg := List.replicate (2) ⟨((-4,-2),.east),((-5,-1),.west),2⟩
theorem load25 (d : Split m) (hc : d.c < m) : Build m (b83 d) (group25 d) (b84 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := doubles m ((-4,-2),.east) ((-4,-1),.north) (b83 d) (2) (by decide) (by decide) rfl (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b85 (d : Split m) : Tape := put (b84 d) (-3,-4) (1)
def b86 (d : Split m) : Tape := quad (b85 d) ((-2,-4),.east) ((-2,-3),.north) ((-3,-3),.west) ((-3,-4),.south) (2)
def b87 (d : Split m) : Tape := put (b86 d) (-2,-4) (1)
def b88 (d : Split m) : Tape := quad (b87 d) ((-2,-5),.south) ((-1,-5),.east) ((-1,-4),.north) ((-2,-4),.west) (m-d.b-1)
def b89 (d : Split m) : Tape := put (b88 d) (-2,-5) (1)

def group26 (d : Split m) : List Leg := [⟨((-3,-4),.north),((-3,-5),.west),1+4*(2)+1+4*(m-d.b-1)+1⟩]
theorem load26 (d : Split m) (hc : d.c < m) : Build m (b84 d) (group26 d) (b89 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-3,-4),.north) (b84 d) .right (by decide)
    (by simp [b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 3 <;> (try unfold limit) <;> omega)
  have h1 := cycles m ((-2,-4),.east) ((-2,-3),.north) ((-3,-3),.west) ((-3,-4),.south) (b85 d) (2) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-2,-4),.east) (b86 d) .right (by decide)
    (by simp [b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 2 <;> (try unfold limit) <;> omega)
  have h3 := cycles m ((-2,-5),.south) ((-1,-5),.east) ((-1,-4),.north) ((-2,-4),.west) (b87 d) (m-d.b-1) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-2,-5),.south) (b88 d) .right (by decide)
    (by simp [b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 2 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((((h0.seq h1).seq h2).seq h3).seq h4)

def b90 (d : Split m) : Tape := put (b89 d) (-3,-4) (m-1)

def group27 (d : Split m) : List Leg := List.replicate (m-1) ⟨((-3,-4),.north),((-4,-4),.west),1⟩
theorem load27 (d : Split m) (hc : d.c < m) : Build m (b89 d) (group27 d) (b90 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-3,-4),.north) (b89 d) (m-1) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b91 (d : Split m) : Tape := put (b90 d) (-2,-5) (m-d.b-2)

def group28 (d : Split m) : List Leg := List.replicate (m-d.b-2) ⟨((-2,-5),.north),((-3,-5),.west),1⟩
theorem load28 (d : Split m) (hc : d.c < m) : Build m (b90 d) (group28 d) (b91 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-2,-5),.north) (b90 d) (m-d.b-2) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b92 (d : Split m) : Tape := put (b91 d) (-3,-4) (1)
def b93 (d : Split m) : Tape := put (b92 d) (-2,-4) (1)
def b94 (d : Split m) : Tape := put (b93 d) (-2,-3) (1)
def b95 (d : Split m) : Tape := quad (b94 d) ((-1,-3),.east) ((-1,-2),.north) ((-2,-2),.west) ((-2,-3),.south) (2)
def b96 (d : Split m) : Tape := put (b95 d) (-1,-3) (1)
def b97 (d : Split m) : Tape := put (b96 d) (-1,-4) (1)
def b98 (d : Split m) : Tape := put (b97 d) (0,-4) (1)
def b99 (d : Split m) : Tape := put (b98 d) (0,-3) (1)
def b100 (d : Split m) : Tape := put (b99 d) (1,-3) (1)
def b101 (d : Split m) : Tape := put (b100 d) (1,-2) (1)
def b102 (d : Split m) : Tape := quad (b101 d) ((2,-2),.east) ((2,-1),.north) ((1,-1),.west) ((1,-2),.south) (m)
def b103 (d : Split m) : Tape := put (b102 d) (2,-2) (1)
def b104 (d : Split m) : Tape := quad (b103 d) ((2,-3),.south) ((3,-3),.east) ((3,-2),.north) ((2,-2),.west) (m-d.c)
def b105 (d : Split m) : Tape := put (b104 d) (2,-3) (1)
def b106 (d : Split m) : Tape := put (b105 d) (1,-3) (1)

def group29 (d : Split m) : List Leg := [⟨((-3,-4),.north),((1,-4),.south),1+1+1+4*(2)+1+1+1+1+1+1+4*(m)+1+4*(m-d.c)+1+1⟩]
theorem load29 (d : Split m) (hc : d.c < m) : Build m (b91 d) (group29 d) (b106 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-3,-4),.north) (b91 d) .right (by decide)
    (by simp [b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 4 <;> (try unfold limit) <;> omega)
  have h1 := Run.step (m:=m) ((-2,-4),.east) (b92 d) .left (by decide)
    (by simp [b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-2,-3),.north) (b93 d) .right (by decide)
    (by simp [b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 2 <;> (try unfold limit) <;> omega)
  have h3 := cycles m ((-1,-3),.east) ((-1,-2),.north) ((-2,-2),.west) ((-2,-3),.south) (b94 d) (2) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-1,-3),.east) (b95 d) .right (by decide)
    (by simp [b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h5 := Run.step (m:=m) ((-1,-4),.south) (b96 d) .left (by decide)
    (by simp [b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h6 := Run.step (m:=m) ((0,-4),.east) (b97 d) .left (by decide)
    (by simp [b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h7 := Run.step (m:=m) ((0,-3),.north) (b98 d) .right (by decide)
    (by simp [b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h8 := Run.step (m:=m) ((1,-3),.east) (b99 d) .left (by decide)
    (by simp [b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h9 := Run.step (m:=m) ((1,-2),.north) (b100 d) .right (by decide)
    (by simp [b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h10 := cycles m ((2,-2),.east) ((2,-1),.north) ((1,-1),.west) ((1,-2),.south) (b101 d) (m) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h11 := Run.step (m:=m) ((2,-2),.east) (b102 d) .right (by decide)
    (by simp [b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h12 := cycles m ((2,-3),.south) ((3,-3),.east) ((3,-2),.north) ((2,-2),.west) (b103 d) (m-d.c) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h13 := Run.step (m:=m) ((2,-3),.south) (b104 d) .right (by decide)
    (by simp [b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h14 := Run.step (m:=m) ((1,-3),.west) (b105 d) .left (by decide)
    (by simp [b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((((((((((((((h0.seq h1).seq h2).seq h3).seq h4).seq h5).seq h6).seq h7).seq h8).seq h9).seq h10).seq h11).seq h12).seq h13).seq h14)

def b107 (d : Split m) : Tape := put (put (b106 d) (2,-3) (m-d.c-1)) (1,-3) (m-d.c-1)

def group30 (d : Split m) : List Leg := List.replicate (m-d.c-1) ⟨((2,-3),.north),((1,-4),.south),2⟩
theorem load30 (d : Split m) (hc : d.c < m) : Build m (b106 d) (group30 d) (b107 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := doubles m ((2,-3),.north) ((1,-3),.west) (b106 d) (m-d.c-1) (by decide) (by decide) rfl (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b108 (d : Split m) : Tape := put (b107 d) (-4,-2) (1)
def b109 (d : Split m) : Tape := quad (b108 d) ((-4,-3),.south) ((-3,-3),.east) ((-3,-2),.north) ((-4,-2),.west) (m-d.a-1)
def b110 (d : Split m) : Tape := put (b109 d) (-4,-3) (1)

def group31 (d : Split m) : List Leg := [⟨((-4,-2),.east),((-5,-3),.west),1+4*(m-d.a-1)+1⟩]
theorem load31 (d : Split m) (hc : d.c < m) : Build m (b107 d) (group31 d) (b110 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-4,-2),.east) (b107 d) .right (by decide)
    (by simp [b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h1 := cycles m ((-4,-3),.south) ((-3,-3),.east) ((-3,-2),.north) ((-4,-2),.west) (b108 d) (m-d.a-1) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-4,-3),.south) (b109 d) .right (by decide)
    (by simp [b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 2 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((h0.seq h1).seq h2)

def b111 (d : Split m) : Tape := put (b110 d) (-4,-3) (m-d.a-3)

def group32 (d : Split m) : List Leg := List.replicate (m-d.a-3) ⟨((-4,-3),.north),((-5,-3),.west),1⟩
theorem load32 (d : Split m) (hc : d.c < m) : Build m (b110 d) (group32 d) (b111 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-4,-3),.north) (b110 d) (m-d.a-3) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b112 (d : Split m) : Tape := put (b111 d) (-5,0) (1)
def b113 (d : Split m) : Tape := quad (b112 d) ((-4,0),.east) ((-4,1),.north) ((-5,1),.west) ((-5,0),.south) (m-1)
def b114 (d : Split m) : Tape := put (b113 d) (-4,0) (1)
def b115 (d : Split m) : Tape := quad (b114 d) ((-4,-1),.south) ((-3,-1),.east) ((-3,0),.north) ((-4,0),.west) (m-1)
def b116 (d : Split m) : Tape := put (b115 d) (-4,-1) (1)

def group33 (d : Split m) : List Leg := [⟨((-5,0),.north),((-5,-1),.west),1+4*(m-1)+1+4*(m-1)+1⟩]
theorem load33 (d : Split m) (hc : d.c < m) : Build m (b111 d) (group33 d) (b116 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-5,0),.north) (b111 d) .right (by decide)
    (by simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h1 := cycles m ((-4,0),.east) ((-4,1),.north) ((-5,1),.west) ((-5,0),.south) (b112 d) (m-1) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-4,0),.east) (b113 d) .right (by decide)
    (by simp [b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h3 := cycles m ((-4,-1),.south) ((-3,-1),.east) ((-3,0),.north) ((-4,0),.west) (b114 d) (m-1) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-4,-1),.south) (b115 d) .right (by decide)
    (by simp [b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((((h0.seq h1).seq h2).seq h3).seq h4)

def plan (d : Split m) :=
  ((((((group1 d) ++
  (group2 d)) ++
  ((group3 d) ++
  (group4 d))) ++
  (((group5 d) ++
  (group6 d)) ++
  ((group7 d) ++
  (group8 d)))) ++
  ((((group9 d) ++
  (group10 d)) ++
  ((group11 d) ++
  (group12 d))) ++
  (((group13 d) ++
  (group14 d)) ++
  ((group15 d) ++
  (group16 d))))) ++
  (((((group17 d) ++
  (group18 d)) ++
  ((group19 d) ++
  (group20 d))) ++
  (((group21 d) ++
  (group22 d)) ++
  ((group23 d) ++
  (group24 d)))) ++
  ((((group25 d) ++
  (group26 d)) ++
  ((group27 d) ++
  (group28 d))) ++
  (((group29 d) ++
  (group30 d)) ++
  ((group31 d) ++
  ((group32 d) ++
  (group33 d)))))))
theorem load (d : Split m) (hc : d.c < m) : Build m (fun _ => 0) (plan d) (b116 d) := by
  exact ((((((load1 d hc).join (load2 d hc)).join ((load3 d hc).join (load4 d hc))).join (((load5 d hc).join (load6 d hc)).join ((load7 d hc).join (load8 d hc)))).join ((((load9 d hc).join (load10 d hc)).join ((load11 d hc).join (load12 d hc))).join (((load13 d hc).join (load14 d hc)).join ((load15 d hc).join (load16 d hc))))).join (((((load17 d hc).join (load18 d hc)).join ((load19 d hc).join (load20 d hc))).join (((load21 d hc).join (load22 d hc)).join ((load23 d hc).join (load24 d hc)))).join ((((load25 d hc).join (load26 d hc)).join ((load27 d hc).join (load28 d hc))).join (((load29 d hc).join (load30 d hc)).join ((load31 d hc).join ((load32 d hc).join (load33 d hc)))))))


private theorem v0 (d : Split m) (hc : d.c < m) :
    b116 d (-5, 0) = Peel.reduced m (-5, 0) - debit d (-5, 0) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v1 (d : Split m) (hc : d.c < m) :
    b116 d (-5, 1) = Peel.reduced m (-5, 1) - debit d (-5, 1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v2 (d : Split m) (hc : d.c < m) :
    b116 d (-4, -3) = Peel.reduced m (-4, -3) - debit d (-4, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v3 (d : Split m) (hc : d.c < m) :
    b116 d (-4, -2) = Peel.reduced m (-4, -2) - debit d (-4, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v4 (d : Split m) (hc : d.c < m) :
    b116 d (-4, -1) = Peel.reduced m (-4, -1) - debit d (-4, -1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v5 (d : Split m) (hc : d.c < m) :
    b116 d (-4, 0) = Peel.reduced m (-4, 0) - debit d (-4, 0) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v6 (d : Split m) (hc : d.c < m) :
    b116 d (-4, 1) = Peel.reduced m (-4, 1) - debit d (-4, 1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v7 (d : Split m) (hc : d.c < m) :
    b116 d (-3, -4) = Peel.reduced m (-3, -4) - debit d (-3, -4) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v8 (d : Split m) (hc : d.c < m) :
    b116 d (-3, -3) = Peel.reduced m (-3, -3) - debit d (-3, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v9 (d : Split m) (hc : d.c < m) :
    b116 d (-3, -2) = Peel.reduced m (-3, -2) - debit d (-3, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v10 (d : Split m) (hc : d.c < m) :
    b116 d (-3, -1) = Peel.reduced m (-3, -1) - debit d (-3, -1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v11 (d : Split m) (hc : d.c < m) :
    b116 d (-3, 0) = Peel.reduced m (-3, 0) - debit d (-3, 0) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v12 (d : Split m) (hc : d.c < m) :
    b116 d (-2, -5) = Peel.reduced m (-2, -5) - debit d (-2, -5) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v13 (d : Split m) (hc : d.c < m) :
    b116 d (-2, -4) = Peel.reduced m (-2, -4) - debit d (-2, -4) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v14 (d : Split m) (hc : d.c < m) :
    b116 d (-2, -3) = Peel.reduced m (-2, -3) - debit d (-2, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v15 (d : Split m) (hc : d.c < m) :
    b116 d (-2, -2) = Peel.reduced m (-2, -2) - debit d (-2, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v16 (d : Split m) (hc : d.c < m) :
    b116 d (-2, -1) = Peel.reduced m (-2, -1) - debit d (-2, -1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v17 (d : Split m) (hc : d.c < m) :
    b116 d (-2, 0) = Peel.reduced m (-2, 0) - debit d (-2, 0) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v18 (d : Split m) (hc : d.c < m) :
    b116 d (-1, -5) = Peel.reduced m (-1, -5) - debit d (-1, -5) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v19 (d : Split m) (hc : d.c < m) :
    b116 d (-1, -4) = Peel.reduced m (-1, -4) - debit d (-1, -4) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v20 (d : Split m) (hc : d.c < m) :
    b116 d (-1, -3) = Peel.reduced m (-1, -3) - debit d (-1, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v21 (d : Split m) (hc : d.c < m) :
    b116 d (-1, -2) = Peel.reduced m (-1, -2) - debit d (-1, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v22 (d : Split m) (hc : d.c < m) :
    b116 d (-1, -1) = Peel.reduced m (-1, -1) - debit d (-1, -1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v23 (d : Split m) (hc : d.c < m) :
    b116 d (-1, 0) = Peel.reduced m (-1, 0) - debit d (-1, 0) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v24 (d : Split m) (hc : d.c < m) :
    b116 d (0, -4) = Peel.reduced m (0, -4) - debit d (0, -4) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v25 (d : Split m) (hc : d.c < m) :
    b116 d (0, -3) = Peel.reduced m (0, -3) - debit d (0, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v26 (d : Split m) (hc : d.c < m) :
    b116 d (0, -2) = Peel.reduced m (0, -2) - debit d (0, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v27 (d : Split m) (hc : d.c < m) :
    b116 d (1, -3) = Peel.reduced m (1, -3) - debit d (1, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v28 (d : Split m) (hc : d.c < m) :
    b116 d (1, -2) = Peel.reduced m (1, -2) - debit d (1, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v29 (d : Split m) (hc : d.c < m) :
    b116 d (1, -1) = Peel.reduced m (1, -1) - debit d (1, -1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v30 (d : Split m) (hc : d.c < m) :
    b116 d (2, -3) = Peel.reduced m (2, -3) - debit d (2, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v31 (d : Split m) (hc : d.c < m) :
    b116 d (2, -2) = Peel.reduced m (2, -2) - debit d (2, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v32 (d : Split m) (hc : d.c < m) :
    b116 d (2, -1) = Peel.reduced m (2, -1) - debit d (2, -1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v33 (d : Split m) (hc : d.c < m) :
    b116 d (3, -3) = Peel.reduced m (3, -3) - debit d (3, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v34 (d : Split m) (hc : d.c < m) :
    b116 d (3, -2) = Peel.reduced m (3, -2) - debit d (3, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

theorem same (d : Split m) (hc : d.c < m) :
    b116 d = Boundary.b111 d := by
  funext x
  rw [Boundary.value d hc]
  by_cases e0 : x = (-5, 0)
  · subst x; exact v0 d hc
  by_cases e1 : x = (-5, 1)
  · subst x; exact v1 d hc
  by_cases e2 : x = (-4, -3)
  · subst x; exact v2 d hc
  by_cases e3 : x = (-4, -2)
  · subst x; exact v3 d hc
  by_cases e4 : x = (-4, -1)
  · subst x; exact v4 d hc
  by_cases e5 : x = (-4, 0)
  · subst x; exact v5 d hc
  by_cases e6 : x = (-4, 1)
  · subst x; exact v6 d hc
  by_cases e7 : x = (-3, -4)
  · subst x; exact v7 d hc
  by_cases e8 : x = (-3, -3)
  · subst x; exact v8 d hc
  by_cases e9 : x = (-3, -2)
  · subst x; exact v9 d hc
  by_cases e10 : x = (-3, -1)
  · subst x; exact v10 d hc
  by_cases e11 : x = (-3, 0)
  · subst x; exact v11 d hc
  by_cases e12 : x = (-2, -5)
  · subst x; exact v12 d hc
  by_cases e13 : x = (-2, -4)
  · subst x; exact v13 d hc
  by_cases e14 : x = (-2, -3)
  · subst x; exact v14 d hc
  by_cases e15 : x = (-2, -2)
  · subst x; exact v15 d hc
  by_cases e16 : x = (-2, -1)
  · subst x; exact v16 d hc
  by_cases e17 : x = (-2, 0)
  · subst x; exact v17 d hc
  by_cases e18 : x = (-1, -5)
  · subst x; exact v18 d hc
  by_cases e19 : x = (-1, -4)
  · subst x; exact v19 d hc
  by_cases e20 : x = (-1, -3)
  · subst x; exact v20 d hc
  by_cases e21 : x = (-1, -2)
  · subst x; exact v21 d hc
  by_cases e22 : x = (-1, -1)
  · subst x; exact v22 d hc
  by_cases e23 : x = (-1, 0)
  · subst x; exact v23 d hc
  by_cases e24 : x = (0, -4)
  · subst x; exact v24 d hc
  by_cases e25 : x = (0, -3)
  · subst x; exact v25 d hc
  by_cases e26 : x = (0, -2)
  · subst x; exact v26 d hc
  by_cases e27 : x = (1, -3)
  · subst x; exact v27 d hc
  by_cases e28 : x = (1, -2)
  · subst x; exact v28 d hc
  by_cases e29 : x = (1, -1)
  · subst x; exact v29 d hc
  by_cases e30 : x = (2, -3)
  · subst x; exact v30 d hc
  by_cases e31 : x = (2, -2)
  · subst x; exact v31 d hc
  by_cases e32 : x = (2, -1)
  · subst x; exact v32 d hc
  by_cases e33 : x = (3, -3)
  · subst x; exact v33 d hc
  by_cases e34 : x = (3, -2)
  · subst x; exact v34 d hc
  simp [b116, b115, b114, b113, b112, b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34]

theorem aligned_plan (d : Split m) : Good (plan d) := by
  unfold Good
  simp only [plan,List.mem_append,or_assoc]
  intro z h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · simp [group1,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group2,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group3,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group4,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group5,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group6,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group7,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group8,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group9,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group10,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group11,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group12,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group13,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group14,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group15,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group16,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group17,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group18,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group19,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group20,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group21,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group22,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group23,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group24,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group25,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group26,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group27,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group28,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group29,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group30,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group31,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group32,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group33,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl

theorem prepare (d : Split m) (hc : d.c < m) :
    Build m (fun _ => 0) (plan d) (Boundary.b111 d) ∧ Good (plan d) ∧
    bill (fun z => if z.inlet = ((-1,-5),.west) then 1 else 0) (plan d) = m+1 ∧
    bill (fun z => if z.inlet = ((0,-4),.west) then 1 else 0) (plan d) = m+3 ∧
    (plan d).length = 12*(m+2)-9 := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  refine ⟨same d hc ▸ load d hc, aligned_plan d, ?_, ?_, ?_⟩
  all_goals
    simp only [plan,combine,List.length_append]
    simp only [group1, group2, group3, group4, group5, group6, group7, group8, group9, group10, group11, group12, group13, group14, group15, group16, group17, group18, group19, group20, group21, group22, group23, group24, group25, group26, group27, group28, group29, group30, group31, group32, group33,multiply,List.length_replicate,List.length_cons,List.length_nil]
    simp [bill] <;> omega

#print axioms prepare
end TurmiteLean.Highways.SingleRight.Second.Atlas.Boundary.Ports01
