import Boundary

/-! Load an initially empty protected region with 34 groups of trips. -/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Boundary
open Lift FreeTurn Reachability Peel
variable {m k j : Nat} {p q r s : Pose} {f g u : Tape}
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
def b0 (_d : Split m) : Tape := fun _ => 0
def b1 (d : Split m) : Tape := put (b0 d) (-2,-5) (m)

def group1 (d : Split m) : List Leg := List.replicate (m) ⟨((-2,-5),.north),((-3,-5),.west),1⟩
theorem load1 (d : Split m) (hc : d.c < m) : Build m (b0 d) (group1 d) (b1 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-2,-5),.north) (b0 d) (m) (by decide) (by decide)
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

def b3 (d : Split m) : Tape := put (b2 d) (-2,-5) (1)
def b4 (d : Split m) : Tape := quad (b3 d) ((-1,-5),.east) ((-1,-4),.north) ((-2,-4),.west) ((-2,-5),.south) (m)
def b5 (d : Split m) : Tape := put (b4 d) (-1,-5) (1)

def group3 (d : Split m) : List Leg := [⟨((-2,-5),.north),((-1,-6),.south),1+4*(m)+1⟩]
theorem load3 (d : Split m) (hc : d.c < m) : Build m (b2 d) (group3 d) (b5 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-2,-5),.north) (b2 d) .right (by decide)
    (by simp [b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h1 := cycles m ((-1,-5),.east) ((-1,-4),.north) ((-2,-4),.west) ((-2,-5),.south) (b3 d) (m) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-1,-5),.east) (b4 d) .right (by decide)
    (by simp [b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((h0.seq h1).seq h2)

def b6 (d : Split m) : Tape := put (b5 d) (-1,-5) (d.c)

def group4 (d : Split m) : List Leg := List.replicate (d.c) ⟨((-1,-5),.west),((-1,-6),.south),1⟩
theorem load4 (d : Split m) (hc : d.c < m) : Build m (b5 d) (group4 d) (b6 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-1,-5),.west) (b5 d) (d.c) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b7 (d : Split m) : Tape := put (b6 d) (-2,-5) (1)

def group5 (d : Split m) : List Leg := List.replicate (1) ⟨((-2,-5),.north),((-3,-5),.west),1⟩
theorem load5 (d : Split m) (hc : d.c < m) : Build m (b6 d) (group5 d) (b7 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-2,-5),.north) (b6 d) (1) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b8 (d : Split m) : Tape := put (b7 d) (-3,-4) (m)

def group6 (d : Split m) : List Leg := List.replicate (m) ⟨((-3,-4),.north),((-4,-4),.west),1⟩
theorem load6 (d : Split m) (hc : d.c < m) : Build m (b7 d) (group6 d) (b8 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-3,-4),.north) (b7 d) (m) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b9 (d : Split m) : Tape := put (b8 d) (-4,-3) (1)
def b10 (d : Split m) : Tape := quad (b9 d) ((-3,-3),.east) ((-3,-2),.north) ((-4,-2),.west) ((-4,-3),.south) (m)
def b11 (d : Split m) : Tape := put (b10 d) (-3,-3) (1)
def b12 (d : Split m) : Tape := put (b11 d) (-3,-4) (1)

def group7 (d : Split m) : List Leg := [⟨((-4,-3),.north),((-4,-4),.west),1+4*(m)+1+1⟩]
theorem load7 (d : Split m) (hc : d.c < m) : Build m (b8 d) (group7 d) (b12 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-4,-3),.north) (b8 d) .right (by decide)
    (by simp [b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h1 := cycles m ((-3,-3),.east) ((-3,-2),.north) ((-4,-2),.west) ((-4,-3),.south) (b9 d) (m) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-3,-3),.east) (b10 d) .right (by decide)
    (by simp [b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h3 := Run.step (m:=m) ((-3,-4),.south) (b11 d) .right (by decide)
    (by simp [b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) (((h0.seq h1).seq h2).seq h3)

def b13 (d : Split m) : Tape := put (b12 d) (-4,-3) (1)

def group8 (d : Split m) : List Leg := List.replicate (1) ⟨((-4,-3),.north),((-5,-3),.west),1⟩
theorem load8 (d : Split m) (hc : d.c < m) : Build m (b12 d) (group8 d) (b13 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-4,-3),.north) (b12 d) (1) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b14 (d : Split m) : Tape := put (b13 d) (-3,-4) (2)

def group9 (d : Split m) : List Leg := List.replicate (2) ⟨((-3,-4),.north),((-4,-4),.west),1⟩
theorem load9 (d : Split m) (hc : d.c < m) : Build m (b13 d) (group9 d) (b14 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-3,-4),.north) (b13 d) (2) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b15 (d : Split m) : Tape := put (b14 d) (-2,-5) (1)
def b16 (d : Split m) : Tape := put (b15 d) (-1,-5) (1)
def b17 (d : Split m) : Tape := put (b16 d) (-1,-4) (1)
def b18 (d : Split m) : Tape := quad (b17 d) ((0,-4),.east) ((0,-3),.north) ((-1,-3),.west) ((-1,-4),.south) (m)
def b19 (d : Split m) : Tape := put (b18 d) (0,-4) (1)

def group10 (d : Split m) : List Leg := [⟨((-2,-5),.north),((0,-5),.south),1+1+1+4*(m)+1⟩]
theorem load10 (d : Split m) (hc : d.c < m) : Build m (b14 d) (group10 d) (b19 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-2,-5),.north) (b14 d) .right (by decide)
    (by simp [b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h1 := Run.step (m:=m) ((-1,-5),.east) (b15 d) .left (by decide)
    (by simp [b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-1,-4),.north) (b16 d) .right (by decide)
    (by simp [b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h3 := cycles m ((0,-4),.east) ((0,-3),.north) ((-1,-3),.west) ((-1,-4),.south) (b17 d) (m) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((0,-4),.east) (b18 d) .right (by decide)
    (by simp [b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((((h0.seq h1).seq h2).seq h3).seq h4)

def b20 (d : Split m) : Tape := put (b19 d) (0,-4) (m-d.c)

def group11 (d : Split m) : List Leg := List.replicate (m-d.c) ⟨((0,-4),.west),((0,-5),.south),1⟩
theorem load11 (d : Split m) (hc : d.c < m) : Build m (b19 d) (group11 d) (b20 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((0,-4),.west) (b19 d) (m-d.c) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b21 (d : Split m) : Tape := put (b20 d) (-1,-5) (m-d.c)

def group12 (d : Split m) : List Leg := List.replicate (m-d.c) ⟨((-1,-5),.west),((-1,-6),.south),1⟩
theorem load12 (d : Split m) (hc : d.c < m) : Build m (b20 d) (group12 d) (b21 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-1,-5),.west) (b20 d) (m-d.c) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b22 (d : Split m) : Tape := put (b21 d) (-1,-5) (1)
def b23 (d : Split m) : Tape := put (b22 d) (-1,-4) (1)
def b24 (d : Split m) : Tape := put (b23 d) (-2,-4) (1)
def b25 (d : Split m) : Tape := quad (b24 d) ((-2,-3),.north) ((-3,-3),.west) ((-3,-4),.south) ((-2,-4),.east) (m-1)
def b26 (d : Split m) : Tape := put (b25 d) (-2,-3) (1)
def b27 (d : Split m) : Tape := put (b26 d) (-3,-3) (1)
def b28 (d : Split m) : Tape := put (b27 d) (-3,-4) (1)

def group13 (d : Split m) : List Leg := [⟨((-1,-5),.west),((-4,-4),.west),1+1+1+4*(m-1)+1+1+1⟩]
theorem load13 (d : Split m) (hc : d.c < m) : Build m (b21 d) (group13 d) (b28 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-1,-5),.west) (b21 d) .right (by decide)
    (by simp [b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h1 := Run.step (m:=m) ((-1,-4),.north) (b22 d) .left (by decide)
    (by simp [b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-2,-4),.west) (b23 d) .right (by decide)
    (by simp [b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h3 := cycles m ((-2,-3),.north) ((-3,-3),.west) ((-3,-4),.south) ((-2,-4),.east) (b24 d) (m-1) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-2,-3),.north) (b25 d) .left (by decide)
    (by simp [b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h5 := Run.step (m:=m) ((-3,-3),.west) (b26 d) .left (by decide)
    (by simp [b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h6 := Run.step (m:=m) ((-3,-4),.south) (b27 d) .right (by decide)
    (by simp [b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((((((h0.seq h1).seq h2).seq h3).seq h4).seq h5).seq h6)

def b29 (d : Split m) : Tape := put (b28 d) (-3,-4) (m-1)

def group14 (d : Split m) : List Leg := List.replicate (m-1) ⟨((-3,-4),.north),((-4,-4),.west),1⟩
theorem load14 (d : Split m) (hc : d.c < m) : Build m (b28 d) (group14 d) (b29 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-3,-4),.north) (b28 d) (m-1) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b30 (d : Split m) : Tape := put (b29 d) (-4,-3) (1)
def b31 (d : Split m) : Tape := put (b30 d) (-3,-3) (1)
def b32 (d : Split m) : Tape := put (b31 d) (-3,-2) (1)
def b33 (d : Split m) : Tape := quad (b32 d) ((-2,-2),.east) ((-2,-1),.north) ((-3,-1),.west) ((-3,-2),.south) (m)
def b34 (d : Split m) : Tape := put (b33 d) (-2,-2) (1)
def b35 (d : Split m) : Tape := put (b34 d) (-2,-3) (1)
def b36 (d : Split m) : Tape := put (b35 d) (-3,-3) (1)
def b37 (d : Split m) : Tape := put (b36 d) (-3,-2) (1)
def b38 (d : Split m) : Tape := put (b37 d) (-4,-2) (1)
def b39 (d : Split m) : Tape := put (b38 d) (-4,-1) (1)

def group15 (d : Split m) : List Leg := [⟨((-4,-3),.north),((-5,-1),.west),1+1+1+4*(m)+1+1+1+1+1+1⟩]
theorem load15 (d : Split m) (hc : d.c < m) : Build m (b29 d) (group15 d) (b39 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-4,-3),.north) (b29 d) .right (by decide)
    (by simp [b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h1 := Run.step (m:=m) ((-3,-3),.east) (b30 d) .left (by decide)
    (by simp [b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-3,-2),.north) (b31 d) .right (by decide)
    (by simp [b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h3 := cycles m ((-2,-2),.east) ((-2,-1),.north) ((-3,-1),.west) ((-3,-2),.south) (b32 d) (m) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-2,-2),.east) (b33 d) .right (by decide)
    (by simp [b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h5 := Run.step (m:=m) ((-2,-3),.south) (b34 d) .right (by decide)
    (by simp [b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h6 := Run.step (m:=m) ((-3,-3),.west) (b35 d) .right (by decide)
    (by simp [b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h7 := Run.step (m:=m) ((-3,-2),.north) (b36 d) .left (by decide)
    (by simp [b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h8 := Run.step (m:=m) ((-4,-2),.west) (b37 d) .right (by decide)
    (by simp [b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h9 := Run.step (m:=m) ((-4,-1),.north) (b38 d) .left (by decide)
    (by simp [b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) (((((((((h0.seq h1).seq h2).seq h3).seq h4).seq h5).seq h6).seq h7).seq h8).seq h9)

def b40 (d : Split m) : Tape := put (b39 d) (-5,0) (m-1)

def group16 (d : Split m) : List Leg := List.replicate (m-1) ⟨((-5,0),.north),((-6,0),.west),1⟩
theorem load16 (d : Split m) (hc : d.c < m) : Build m (b39 d) (group16 d) (b40 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-5,0),.north) (b39 d) (m-1) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b41 (d : Split m) : Tape := put (put (b40 d) (-4,-2) (m-1)) (-4,-1) (m-1)

def group17 (d : Split m) : List Leg := List.replicate (m-1) ⟨((-4,-2),.east),((-5,-1),.west),2⟩
theorem load17 (d : Split m) (hc : d.c < m) : Build m (b40 d) (group17 d) (b41 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := doubles m ((-4,-2),.east) ((-4,-1),.north) (b40 d) (m-1) (by decide) (by decide) rfl (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b42 (d : Split m) : Tape := put (b41 d) (-4,-3) (d.a+2)

def group18 (d : Split m) : List Leg := List.replicate (d.a+2) ⟨((-4,-3),.north),((-5,-3),.west),1⟩
theorem load18 (d : Split m) (hc : d.c < m) : Build m (b41 d) (group18 d) (b42 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-4,-3),.north) (b41 d) (d.a+2) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b43 (d : Split m) : Tape := put (b42 d) (-3,-4) (2)

def group19 (d : Split m) : List Leg := List.replicate (2) ⟨((-3,-4),.north),((-4,-4),.west),1⟩
theorem load19 (d : Split m) (hc : d.c < m) : Build m (b42 d) (group19 d) (b43 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-3,-4),.north) (b42 d) (2) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b44 (d : Split m) : Tape := put (b43 d) (-2,-5) (d.b+1)

def group20 (d : Split m) : List Leg := List.replicate (d.b+1) ⟨((-2,-5),.north),((-3,-5),.west),1⟩
theorem load20 (d : Split m) (hc : d.c < m) : Build m (b43 d) (group20 d) (b44 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-2,-5),.north) (b43 d) (d.b+1) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b45 (d : Split m) : Tape := put (b44 d) (-3,-4) (1)
def b46 (d : Split m) : Tape := quad (b45 d) ((-2,-4),.east) ((-2,-3),.north) ((-3,-3),.west) ((-3,-4),.south) (2)
def b47 (d : Split m) : Tape := put (b46 d) (-2,-4) (1)
def b48 (d : Split m) : Tape := put (b47 d) (-2,-5) (1)
def b49 (d : Split m) : Tape := put (b48 d) (-1,-5) (1)
def b50 (d : Split m) : Tape := put (b49 d) (-1,-4) (1)
def b51 (d : Split m) : Tape := put (b50 d) (0,-4) (1)
def b52 (d : Split m) : Tape := put (b51 d) (0,-3) (1)
def b53 (d : Split m) : Tape := quad (b52 d) ((1,-3),.east) ((1,-2),.north) ((0,-2),.west) ((0,-3),.south) (m)
def b54 (d : Split m) : Tape := put (b53 d) (1,-3) (1)

def group21 (d : Split m) : List Leg := [⟨((-3,-4),.north),((1,-4),.south),1+4*(2)+1+1+1+1+1+1+4*(m)+1⟩]
theorem load21 (d : Split m) (hc : d.c < m) : Build m (b44 d) (group21 d) (b54 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-3,-4),.north) (b44 d) .right (by decide)
    (by simp [b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 2 <;> (try unfold limit) <;> omega)
  have h1 := cycles m ((-2,-4),.east) ((-2,-3),.north) ((-3,-3),.west) ((-3,-4),.south) (b45 d) (2) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-2,-4),.east) (b46 d) .right (by decide)
    (by simp [b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h3 := Run.step (m:=m) ((-2,-5),.south) (b47 d) .left (by decide)
    (by simp [b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-1,-5),.east) (b48 d) .left (by decide)
    (by simp [b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h5 := Run.step (m:=m) ((-1,-4),.north) (b49 d) .right (by decide)
    (by simp [b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h6 := Run.step (m:=m) ((0,-4),.east) (b50 d) .left (by decide)
    (by simp [b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h7 := Run.step (m:=m) ((0,-3),.north) (b51 d) .right (by decide)
    (by simp [b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h8 := cycles m ((1,-3),.east) ((1,-2),.north) ((0,-2),.west) ((0,-3),.south) (b52 d) (m) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h9 := Run.step (m:=m) ((1,-3),.east) (b53 d) .right (by decide)
    (by simp [b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) (((((((((h0.seq h1).seq h2).seq h3).seq h4).seq h5).seq h6).seq h7).seq h8).seq h9)

def b55 (d : Split m) : Tape := put (put (b54 d) (2,-3) (d.c)) (1,-3) (d.c)

def group22 (d : Split m) : List Leg := List.replicate (d.c) ⟨((2,-3),.north),((1,-4),.south),2⟩
theorem load22 (d : Split m) (hc : d.c < m) : Build m (b54 d) (group22 d) (b55 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := doubles m ((2,-3),.north) ((1,-3),.west) (b54 d) (d.c) (by decide) (by decide) rfl (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b56 (d : Split m) : Tape := put (b55 d) (0,-4) (d.c)

def group23 (d : Split m) : List Leg := List.replicate (d.c) ⟨((0,-4),.west),((0,-5),.south),1⟩
theorem load23 (d : Split m) (hc : d.c < m) : Build m (b55 d) (group23 d) (b56 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((0,-4),.west) (b55 d) (d.c) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b57 (d : Split m) : Tape := put (b56 d) (0,-4) (1)
def b58 (d : Split m) : Tape := put (b57 d) (0,-3) (1)
def b59 (d : Split m) : Tape := put (b58 d) (-1,-3) (1)
def b60 (d : Split m) : Tape := quad (b59 d) ((-1,-2),.north) ((-2,-2),.west) ((-2,-3),.south) ((-1,-3),.east) (m-1)
def b61 (d : Split m) : Tape := put (b60 d) (-1,-2) (1)
def b62 (d : Split m) : Tape := put (b61 d) (-2,-2) (1)
def b63 (d : Split m) : Tape := put (b62 d) (-2,-3) (1)
def b64 (d : Split m) : Tape := quad (b63 d) ((-3,-3),.west) ((-3,-4),.south) ((-2,-4),.east) ((-2,-3),.north) (m-1)
def b65 (d : Split m) : Tape := put (b64 d) (-3,-3) (1)
def b66 (d : Split m) : Tape := put (b65 d) (-3,-2) (1)
def b67 (d : Split m) : Tape := put (b66 d) (-2,-2) (1)
def b68 (d : Split m) : Tape := put (b67 d) (-2,-1) (1)
def b69 (d : Split m) : Tape := quad (b68 d) ((-1,-1),.east) ((-1,0),.north) ((-2,0),.west) ((-2,-1),.south) (m)
def b70 (d : Split m) : Tape := put (b69 d) (-1,-1) (1)
def b71 (d : Split m) : Tape := put (b70 d) (-1,-2) (1)
def b72 (d : Split m) : Tape := put (b71 d) (-2,-2) (1)
def b73 (d : Split m) : Tape := put (b72 d) (-2,-1) (1)
def b74 (d : Split m) : Tape := put (b73 d) (-3,-1) (1)
def b75 (d : Split m) : Tape := put (b74 d) (-3,0) (1)
def b76 (d : Split m) : Tape := put (b75 d) (-4,0) (1)
def b77 (d : Split m) : Tape := put (b76 d) (-4,-1) (1)

def group24 (d : Split m) : List Leg := [⟨((0,-4),.west),((-5,-1),.west),1+1+1+4*(m-1)+1+1+1+4*(m-1)+1+1+1+1+4*(m)+1+1+1+1+1+1+1+1⟩]
theorem load24 (d : Split m) (hc : d.c < m) : Build m (b56 d) (group24 d) (b77 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((0,-4),.west) (b56 d) .right (by decide)
    (by simp [b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h1 := Run.step (m:=m) ((0,-3),.north) (b57 d) .left (by decide)
    (by simp [b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-1,-3),.west) (b58 d) .right (by decide)
    (by simp [b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h3 := cycles m ((-1,-2),.north) ((-2,-2),.west) ((-2,-3),.south) ((-1,-3),.east) (b59 d) (m-1) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-1,-2),.north) (b60 d) .left (by decide)
    (by simp [b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h5 := Run.step (m:=m) ((-2,-2),.west) (b61 d) .left (by decide)
    (by simp [b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h6 := Run.step (m:=m) ((-2,-3),.south) (b62 d) .right (by decide)
    (by simp [b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h7 := cycles m ((-3,-3),.west) ((-3,-4),.south) ((-2,-4),.east) ((-2,-3),.north) (b63 d) (m-1) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h8 := Run.step (m:=m) ((-3,-3),.west) (b64 d) .right (by decide)
    (by simp [b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 2 <;> (try unfold limit) <;> omega)
  have h9 := Run.step (m:=m) ((-3,-2),.north) (b65 d) .right (by decide)
    (by simp [b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h10 := Run.step (m:=m) ((-2,-2),.east) (b66 d) .left (by decide)
    (by simp [b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h11 := Run.step (m:=m) ((-2,-1),.north) (b67 d) .right (by decide)
    (by simp [b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h12 := cycles m ((-1,-1),.east) ((-1,0),.north) ((-2,0),.west) ((-2,-1),.south) (b68 d) (m) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h13 := Run.step (m:=m) ((-1,-1),.east) (b69 d) .right (by decide)
    (by simp [b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h14 := Run.step (m:=m) ((-1,-2),.south) (b70 d) .right (by decide)
    (by simp [b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h15 := Run.step (m:=m) ((-2,-2),.west) (b71 d) .right (by decide)
    (by simp [b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h16 := Run.step (m:=m) ((-2,-1),.north) (b72 d) .left (by decide)
    (by simp [b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h17 := Run.step (m:=m) ((-3,-1),.west) (b73 d) .right (by decide)
    (by simp [b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h18 := Run.step (m:=m) ((-3,0),.north) (b74 d) .left (by decide)
    (by simp [b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h19 := Run.step (m:=m) ((-4,0),.west) (b75 d) .left (by decide)
    (by simp [b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h20 := Run.step (m:=m) ((-4,-1),.south) (b76 d) .right (by decide)
    (by simp [b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((((((((((((((((((((h0.seq h1).seq h2).seq h3).seq h4).seq h5).seq h6).seq h7).seq h8).seq h9).seq h10).seq h11).seq h12).seq h13).seq h14).seq h15).seq h16).seq h17).seq h18).seq h19).seq h20)

def b78 (d : Split m) : Tape := put (put (b77 d) (-4,-2) (2)) (-4,-1) (2)

def group25 (d : Split m) : List Leg := List.replicate (2) ⟨((-4,-2),.east),((-5,-1),.west),2⟩
theorem load25 (d : Split m) (hc : d.c < m) : Build m (b77 d) (group25 d) (b78 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := doubles m ((-4,-2),.east) ((-4,-1),.north) (b77 d) (2) (by decide) (by decide) rfl (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b79 (d : Split m) : Tape := put (b78 d) (-5,0) (1)

def group26 (d : Split m) : List Leg := List.replicate (1) ⟨((-5,0),.north),((-6,0),.west),1⟩
theorem load26 (d : Split m) (hc : d.c < m) : Build m (b78 d) (group26 d) (b79 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-5,0),.north) (b78 d) (1) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b80 (d : Split m) : Tape := put (b79 d) (-5,0) (1)
def b81 (d : Split m) : Tape := quad (b80 d) ((-4,0),.east) ((-4,1),.north) ((-5,1),.west) ((-5,0),.south) (m-1)
def b82 (d : Split m) : Tape := put (b81 d) (-4,0) (1)
def b83 (d : Split m) : Tape := quad (b82 d) ((-4,-1),.south) ((-3,-1),.east) ((-3,0),.north) ((-4,0),.west) (m-1)
def b84 (d : Split m) : Tape := put (b83 d) (-4,-1) (1)

def group27 (d : Split m) : List Leg := [⟨((-5,0),.north),((-5,-1),.west),1+4*(m-1)+1+4*(m-1)+1⟩]
theorem load27 (d : Split m) (hc : d.c < m) : Build m (b79 d) (group27 d) (b84 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-5,0),.north) (b79 d) .right (by decide)
    (by simp [b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h1 := cycles m ((-4,0),.east) ((-4,1),.north) ((-5,1),.west) ((-5,0),.south) (b80 d) (m-1) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-4,0),.east) (b81 d) .right (by decide)
    (by simp [b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h3 := cycles m ((-4,-1),.south) ((-3,-1),.east) ((-3,0),.north) ((-4,0),.west) (b82 d) (m-1) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-4,-1),.south) (b83 d) .right (by decide)
    (by simp [b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((((h0.seq h1).seq h2).seq h3).seq h4)

def b85 (d : Split m) : Tape := put (b84 d) (-4,-2) (1)
def b86 (d : Split m) : Tape := quad (b85 d) ((-4,-3),.south) ((-3,-3),.east) ((-3,-2),.north) ((-4,-2),.west) (m-1-d.a)
def b87 (d : Split m) : Tape := put (b86 d) (-4,-3) (1)

def group28 (d : Split m) : List Leg := [⟨((-4,-2),.east),((-5,-3),.west),1+4*(m-1-d.a)+1⟩]
theorem load28 (d : Split m) (hc : d.c < m) : Build m (b84 d) (group28 d) (b87 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-4,-2),.east) (b84 d) .right (by decide)
    (by simp [b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h1 := cycles m ((-4,-3),.south) ((-3,-3),.east) ((-3,-2),.north) ((-4,-2),.west) (b85 d) (m-1-d.a) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-4,-3),.south) (b86 d) .right (by decide)
    (by simp [b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 2 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((h0.seq h1).seq h2)

def b88 (d : Split m) : Tape := put (b87 d) (-4,-3) (m-3-d.a)

def group29 (d : Split m) : List Leg := List.replicate (m-3-d.a) ⟨((-4,-3),.north),((-5,-3),.west),1⟩
theorem load29 (d : Split m) (hc : d.c < m) : Build m (b87 d) (group29 d) (b88 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-4,-3),.north) (b87 d) (m-3-d.a) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b89 (d : Split m) : Tape := put (b88 d) (-3,-4) (1)
def b90 (d : Split m) : Tape := quad (b89 d) ((-2,-4),.east) ((-2,-3),.north) ((-3,-3),.west) ((-3,-4),.south) (2)
def b91 (d : Split m) : Tape := put (b90 d) (-2,-4) (1)
def b92 (d : Split m) : Tape := quad (b91 d) ((-2,-5),.south) ((-1,-5),.east) ((-1,-4),.north) ((-2,-4),.west) (m-1-d.b)
def b93 (d : Split m) : Tape := put (b92 d) (-2,-5) (1)

def group30 (d : Split m) : List Leg := [⟨((-3,-4),.north),((-3,-5),.west),1+4*(2)+1+4*(m-1-d.b)+1⟩]
theorem load30 (d : Split m) (hc : d.c < m) : Build m (b88 d) (group30 d) (b93 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-3,-4),.north) (b88 d) .right (by decide)
    (by simp [b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 3 <;> (try unfold limit) <;> omega)
  have h1 := cycles m ((-2,-4),.east) ((-2,-3),.north) ((-3,-3),.west) ((-3,-4),.south) (b89 d) (2) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-2,-4),.east) (b90 d) .right (by decide)
    (by simp [b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 2 <;> (try unfold limit) <;> omega)
  have h3 := cycles m ((-2,-5),.south) ((-1,-5),.east) ((-1,-4),.north) ((-2,-4),.west) (b91 d) (m-1-d.b) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-2,-5),.south) (b92 d) .right (by decide)
    (by simp [b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 2 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((((h0.seq h1).seq h2).seq h3).seq h4)

def b94 (d : Split m) : Tape := put (b93 d) (-2,-5) (m-2-d.b)

def group31 (d : Split m) : List Leg := List.replicate (m-2-d.b) ⟨((-2,-5),.north),((-3,-5),.west),1⟩
theorem load31 (d : Split m) (hc : d.c < m) : Build m (b93 d) (group31 d) (b94 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-2,-5),.north) (b93 d) (m-2-d.b) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b95 (d : Split m) : Tape := put (b94 d) (-3,-4) (m-1)

def group32 (d : Split m) : List Leg := List.replicate (m-1) ⟨((-3,-4),.north),((-4,-4),.west),1⟩
theorem load32 (d : Split m) (hc : d.c < m) : Build m (b94 d) (group32 d) (b95 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-3,-4),.north) (b94 d) (m-1) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b96 (d : Split m) : Tape := put (b95 d) (-3,-4) (1)
def b97 (d : Split m) : Tape := put (b96 d) (-2,-4) (1)
def b98 (d : Split m) : Tape := put (b97 d) (-2,-3) (1)
def b99 (d : Split m) : Tape := quad (b98 d) ((-1,-3),.east) ((-1,-2),.north) ((-2,-2),.west) ((-2,-3),.south) (2)
def b100 (d : Split m) : Tape := put (b99 d) (-1,-3) (1)
def b101 (d : Split m) : Tape := put (b100 d) (-1,-4) (1)
def b102 (d : Split m) : Tape := put (b101 d) (0,-4) (1)
def b103 (d : Split m) : Tape := put (b102 d) (0,-3) (1)
def b104 (d : Split m) : Tape := put (b103 d) (1,-3) (1)
def b105 (d : Split m) : Tape := put (b104 d) (1,-2) (1)
def b106 (d : Split m) : Tape := quad (b105 d) ((2,-2),.east) ((2,-1),.north) ((1,-1),.west) ((1,-2),.south) (m)
def b107 (d : Split m) : Tape := put (b106 d) (2,-2) (1)
def b108 (d : Split m) : Tape := quad (b107 d) ((2,-3),.south) ((3,-3),.east) ((3,-2),.north) ((2,-2),.west) (m-d.c)
def b109 (d : Split m) : Tape := put (b108 d) (2,-3) (1)
def b110 (d : Split m) : Tape := put (b109 d) (1,-3) (1)

def group33 (d : Split m) : List Leg := [⟨((-3,-4),.north),((1,-4),.south),1+1+1+4*(2)+1+1+1+1+1+1+4*(m)+1+4*(m-d.c)+1+1⟩]
theorem load33 (d : Split m) (hc : d.c < m) : Build m (b95 d) (group33 d) (b110 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-3,-4),.north) (b95 d) .right (by decide)
    (by simp [b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 4 <;> (try unfold limit) <;> omega)
  have h1 := Run.step (m:=m) ((-2,-4),.east) (b96 d) .left (by decide)
    (by simp [b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-2,-3),.north) (b97 d) .right (by decide)
    (by simp [b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 2 <;> (try unfold limit) <;> omega)
  have h3 := cycles m ((-1,-3),.east) ((-1,-2),.north) ((-2,-2),.west) ((-2,-3),.south) (b98 d) (2) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-1,-3),.east) (b99 d) .right (by decide)
    (by simp [b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h5 := Run.step (m:=m) ((-1,-4),.south) (b100 d) .left (by decide)
    (by simp [b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h6 := Run.step (m:=m) ((0,-4),.east) (b101 d) .left (by decide)
    (by simp [b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h7 := Run.step (m:=m) ((0,-3),.north) (b102 d) .right (by decide)
    (by simp [b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h8 := Run.step (m:=m) ((1,-3),.east) (b103 d) .left (by decide)
    (by simp [b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h9 := Run.step (m:=m) ((1,-2),.north) (b104 d) .right (by decide)
    (by simp [b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h10 := cycles m ((2,-2),.east) ((2,-1),.north) ((1,-1),.west) ((1,-2),.south) (b105 d) (m) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h11 := Run.step (m:=m) ((2,-2),.east) (b106 d) .right (by decide)
    (by simp [b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h12 := cycles m ((2,-3),.south) ((3,-3),.east) ((3,-2),.north) ((2,-2),.west) (b107 d) (m-d.c) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h13 := Run.step (m:=m) ((2,-3),.south) (b108 d) .right (by decide)
    (by simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h14 := Run.step (m:=m) ((1,-3),.west) (b109 d) .left (by decide)
    (by simp [b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((((((((((((((h0.seq h1).seq h2).seq h3).seq h4).seq h5).seq h6).seq h7).seq h8).seq h9).seq h10).seq h11).seq h12).seq h13).seq h14)

def b111 (d : Split m) : Tape := put (put (b110 d) (2,-3) (m-1-d.c)) (1,-3) (m-1-d.c)

def group34 (d : Split m) : List Leg := List.replicate (m-1-d.c) ⟨((2,-3),.north),((1,-4),.south),2⟩
theorem load34 (d : Split m) (hc : d.c < m) : Build m (b110 d) (group34 d) (b111 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := doubles m ((2,-3),.north) ((1,-3),.west) (b110 d) (m-1-d.c) (by decide) (by decide) rfl (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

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
  ((group16 d) ++
  (group17 d)))))) ++
  (((((group18 d) ++
  (group19 d)) ++
  ((group20 d) ++
  (group21 d))) ++
  (((group22 d) ++
  (group23 d)) ++
  ((group24 d) ++
  (group25 d)))) ++
  ((((group26 d) ++
  (group27 d)) ++
  ((group28 d) ++
  (group29 d))) ++
  (((group30 d) ++
  (group31 d)) ++
  ((group32 d) ++
  ((group33 d) ++
  (group34 d)))))))
theorem load (d : Split m) (hc : d.c < m) : Build m (fun _ => 0) (plan d) (b111 d) := by
  exact ((((((load1 d hc).join (load2 d hc)).join ((load3 d hc).join (load4 d hc))).join (((load5 d hc).join (load6 d hc)).join ((load7 d hc).join (load8 d hc)))).join ((((load9 d hc).join (load10 d hc)).join ((load11 d hc).join (load12 d hc))).join (((load13 d hc).join (load14 d hc)).join ((load15 d hc).join ((load16 d hc).join (load17 d hc)))))).join (((((load18 d hc).join (load19 d hc)).join ((load20 d hc).join (load21 d hc))).join (((load22 d hc).join (load23 d hc)).join ((load24 d hc).join (load25 d hc)))).join ((((load26 d hc).join (load27 d hc)).join ((load28 d hc).join (load29 d hc))).join (((load30 d hc).join (load31 d hc)).join ((load32 d hc).join ((load33 d hc).join (load34 d hc)))))))

#print axioms load
end TurmiteLean.Highways.SingleRight.Second.Atlas.Boundary
