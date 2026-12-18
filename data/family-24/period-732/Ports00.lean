import Conservation

/-! Load an initially empty protected region with 30 groups of trips. -/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Boundary.Ports00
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

def b3 (d : Split m) : Tape := put (b2 d) (-3,-4) (m)

def group3 (d : Split m) : List Leg := List.replicate (m) ⟨((-3,-4),.north),((-4,-4),.west),1⟩
theorem load3 (d : Split m) (hc : d.c < m) : Build m (b2 d) (group3 d) (b3 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-3,-4),.north) (b2 d) (m) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b4 (d : Split m) : Tape := put (b3 d) (-2,-5) (m)

def group4 (d : Split m) : List Leg := List.replicate (m) ⟨((-2,-5),.north),((-3,-5),.west),1⟩
theorem load4 (d : Split m) (hc : d.c < m) : Build m (b3 d) (group4 d) (b4 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-2,-5),.north) (b3 d) (m) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b5 (d : Split m) : Tape := put (b4 d) (-2,-5) (1)
def b6 (d : Split m) : Tape := quad (b5 d) ((-1,-5),.east) ((-1,-4),.north) ((-2,-4),.west) ((-2,-5),.south) (m)
def b7 (d : Split m) : Tape := put (b6 d) (-1,-5) (1)

def group5 (d : Split m) : List Leg := [⟨((-2,-5),.north),((-1,-6),.south),1+4*(m)+1⟩]
theorem load5 (d : Split m) (hc : d.c < m) : Build m (b4 d) (group5 d) (b7 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-2,-5),.north) (b4 d) .right (by decide)
    (by simp [b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h1 := cycles m ((-1,-5),.east) ((-1,-4),.north) ((-2,-4),.west) ((-2,-5),.south) (b5 d) (m) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-1,-5),.east) (b6 d) .right (by decide)
    (by simp [b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((h0.seq h1).seq h2)

def b8 (d : Split m) : Tape := put (b7 d) (-2,-5) (1)

def group6 (d : Split m) : List Leg := List.replicate (1) ⟨((-2,-5),.north),((-3,-5),.west),1⟩
theorem load6 (d : Split m) (hc : d.c < m) : Build m (b7 d) (group6 d) (b8 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-2,-5),.north) (b7 d) (1) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b9 (d : Split m) : Tape := put (b8 d) (-1,-5) (m)

def group7 (d : Split m) : List Leg := List.replicate (m) ⟨((-1,-5),.west),((-1,-6),.south),1⟩
theorem load7 (d : Split m) (hc : d.c < m) : Build m (b8 d) (group7 d) (b9 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-1,-5),.west) (b8 d) (m) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b10 (d : Split m) : Tape := put (b9 d) (-2,-5) (1)
def b11 (d : Split m) : Tape := put (b10 d) (-1,-5) (1)
def b12 (d : Split m) : Tape := put (b11 d) (-1,-4) (1)
def b13 (d : Split m) : Tape := quad (b12 d) ((0,-4),.east) ((0,-3),.north) ((-1,-3),.west) ((-1,-4),.south) (m)
def b14 (d : Split m) : Tape := put (b13 d) (0,-4) (1)

def group8 (d : Split m) : List Leg := [⟨((-2,-5),.north),((0,-5),.south),1+1+1+4*(m)+1⟩]
theorem load8 (d : Split m) (hc : d.c < m) : Build m (b9 d) (group8 d) (b14 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-2,-5),.north) (b9 d) .right (by decide)
    (by simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h1 := Run.step (m:=m) ((-1,-5),.east) (b10 d) .left (by decide)
    (by simp [b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-1,-4),.north) (b11 d) .right (by decide)
    (by simp [b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h3 := cycles m ((0,-4),.east) ((0,-3),.north) ((-1,-3),.west) ((-1,-4),.south) (b12 d) (m) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((0,-4),.east) (b13 d) .right (by decide)
    (by simp [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((((h0.seq h1).seq h2).seq h3).seq h4)

def b15 (d : Split m) : Tape := put (b14 d) (-2,-5) (d.b+1)

def group9 (d : Split m) : List Leg := List.replicate (d.b+1) ⟨((-2,-5),.north),((-3,-5),.west),1⟩
theorem load9 (d : Split m) (hc : d.c < m) : Build m (b14 d) (group9 d) (b15 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-2,-5),.north) (b14 d) (d.b+1) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b16 (d : Split m) : Tape := put (b15 d) (0,-4) (m)

def group10 (d : Split m) : List Leg := List.replicate (m) ⟨((0,-4),.west),((0,-5),.south),1⟩
theorem load10 (d : Split m) (hc : d.c < m) : Build m (b15 d) (group10 d) (b16 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((0,-4),.west) (b15 d) (m) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b17 (d : Split m) : Tape := put (b16 d) (-1,-5) (1)
def b18 (d : Split m) : Tape := put (b17 d) (-1,-4) (1)
def b19 (d : Split m) : Tape := put (b18 d) (-2,-4) (1)
def b20 (d : Split m) : Tape := put (b19 d) (-2,-3) (1)
def b21 (d : Split m) : Tape := put (b20 d) (-3,-3) (1)
def b22 (d : Split m) : Tape := put (b21 d) (-3,-4) (1)

def group11 (d : Split m) : List Leg := [⟨((-1,-5),.west),((-4,-4),.west),1+1+1+1+1+1⟩]
theorem load11 (d : Split m) (hc : d.c < m) : Build m (b16 d) (group11 d) (b22 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-1,-5),.west) (b16 d) .right (by decide)
    (by simp [b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h1 := Run.step (m:=m) ((-1,-4),.north) (b17 d) .left (by decide)
    (by simp [b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-2,-4),.west) (b18 d) .right (by decide)
    (by simp [b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h3 := Run.step (m:=m) ((-2,-3),.north) (b19 d) .left (by decide)
    (by simp [b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-3,-3),.west) (b20 d) .left (by decide)
    (by simp [b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h5 := Run.step (m:=m) ((-3,-4),.south) (b21 d) .right (by decide)
    (by simp [b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) (((((h0.seq h1).seq h2).seq h3).seq h4).seq h5)

def b23 (d : Split m) : Tape := put (b22 d) (-3,-4) (2)

def group12 (d : Split m) : List Leg := List.replicate (2) ⟨((-3,-4),.north),((-4,-4),.west),1⟩
theorem load12 (d : Split m) (hc : d.c < m) : Build m (b22 d) (group12 d) (b23 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-3,-4),.north) (b22 d) (2) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b24 (d : Split m) : Tape := put (b23 d) (-4,-3) (1)
def b25 (d : Split m) : Tape := quad (b24 d) ((-3,-3),.east) ((-3,-2),.north) ((-4,-2),.west) ((-4,-3),.south) (m-1)
def b26 (d : Split m) : Tape := put (b25 d) (-3,-3) (1)
def b27 (d : Split m) : Tape := quad (b26 d) ((-3,-4),.south) ((-2,-4),.east) ((-2,-3),.north) ((-3,-3),.west) (m-1)
def b28 (d : Split m) : Tape := put (b27 d) (-3,-4) (1)

def group13 (d : Split m) : List Leg := [⟨((-4,-3),.north),((-4,-4),.west),1+4*(m-1)+1+4*(m-1)+1⟩]
theorem load13 (d : Split m) (hc : d.c < m) : Build m (b23 d) (group13 d) (b28 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-4,-3),.north) (b23 d) .right (by decide)
    (by simp [b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h1 := cycles m ((-3,-3),.east) ((-3,-2),.north) ((-4,-2),.west) ((-4,-3),.south) (b24 d) (m-1) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-3,-3),.east) (b25 d) .right (by decide)
    (by simp [b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h3 := cycles m ((-3,-4),.south) ((-2,-4),.east) ((-2,-3),.north) ((-3,-3),.west) (b26 d) (m-1) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-3,-4),.south) (b27 d) .right (by decide)
    (by simp [b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((((h0.seq h1).seq h2).seq h3).seq h4)

def b29 (d : Split m) : Tape := put (b28 d) (-4,-3) (2)

def group14 (d : Split m) : List Leg := List.replicate (2) ⟨((-4,-3),.north),((-5,-3),.west),1⟩
theorem load14 (d : Split m) (hc : d.c < m) : Build m (b28 d) (group14 d) (b29 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-4,-3),.north) (b28 d) (2) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b30 (d : Split m) : Tape := put (b29 d) (-3,-4) (m+1)

def group15 (d : Split m) : List Leg := List.replicate (m+1) ⟨((-3,-4),.north),((-4,-4),.west),1⟩
theorem load15 (d : Split m) (hc : d.c < m) : Build m (b29 d) (group15 d) (b30 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-3,-4),.north) (b29 d) (m+1) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b31 (d : Split m) : Tape := put (b30 d) (-4,-3) (1)
def b32 (d : Split m) : Tape := quad (b31 d) ((-3,-3),.east) ((-3,-2),.north) ((-4,-2),.west) ((-4,-3),.south) (1)
def b33 (d : Split m) : Tape := put (b32 d) (-3,-3) (1)
def b34 (d : Split m) : Tape := put (b33 d) (-3,-2) (1)
def b35 (d : Split m) : Tape := quad (b34 d) ((-2,-2),.east) ((-2,-1),.north) ((-3,-1),.west) ((-3,-2),.south) (m)
def b36 (d : Split m) : Tape := put (b35 d) (-2,-2) (1)
def b37 (d : Split m) : Tape := put (b36 d) (-2,-3) (1)
def b38 (d : Split m) : Tape := put (b37 d) (-3,-3) (1)
def b39 (d : Split m) : Tape := put (b38 d) (-3,-2) (1)
def b40 (d : Split m) : Tape := put (b39 d) (-4,-2) (1)
def b41 (d : Split m) : Tape := put (b40 d) (-4,-1) (1)

def group16 (d : Split m) : List Leg := [⟨((-4,-3),.north),((-5,-1),.west),1+4*(1)+1+1+4*(m)+1+1+1+1+1+1⟩]
theorem load16 (d : Split m) (hc : d.c < m) : Build m (b30 d) (group16 d) (b41 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-4,-3),.north) (b30 d) .right (by decide)
    (by simp [b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h1 := cycles m ((-3,-3),.east) ((-3,-2),.north) ((-4,-2),.west) ((-4,-3),.south) (b31 d) (1) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-3,-3),.east) (b32 d) .left (by decide)
    (by simp [b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h3 := Run.step (m:=m) ((-3,-2),.north) (b33 d) .right (by decide)
    (by simp [b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h4 := cycles m ((-2,-2),.east) ((-2,-1),.north) ((-3,-1),.west) ((-3,-2),.south) (b34 d) (m) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h5 := Run.step (m:=m) ((-2,-2),.east) (b35 d) .right (by decide)
    (by simp [b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h6 := Run.step (m:=m) ((-2,-3),.south) (b36 d) .right (by decide)
    (by simp [b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h7 := Run.step (m:=m) ((-3,-3),.west) (b37 d) .right (by decide)
    (by simp [b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h8 := Run.step (m:=m) ((-3,-2),.north) (b38 d) .left (by decide)
    (by simp [b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h9 := Run.step (m:=m) ((-4,-2),.west) (b39 d) .right (by decide)
    (by simp [b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h10 := Run.step (m:=m) ((-4,-1),.north) (b40 d) .left (by decide)
    (by simp [b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((((((((((h0.seq h1).seq h2).seq h3).seq h4).seq h5).seq h6).seq h7).seq h8).seq h9).seq h10)

def b42 (d : Split m) : Tape := put (b41 d) (-4,-3) (d.a+1)

def group17 (d : Split m) : List Leg := List.replicate (d.a+1) ⟨((-4,-3),.north),((-5,-3),.west),1⟩
theorem load17 (d : Split m) (hc : d.c < m) : Build m (b41 d) (group17 d) (b42 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-4,-3),.north) (b41 d) (d.a+1) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b43 (d : Split m) : Tape := put (put (b42 d) (-4,-2) (m-1)) (-4,-1) (m-1)

def group18 (d : Split m) : List Leg := List.replicate (m-1) ⟨((-4,-2),.east),((-5,-1),.west),2⟩
theorem load18 (d : Split m) (hc : d.c < m) : Build m (b42 d) (group18 d) (b43 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := doubles m ((-4,-2),.east) ((-4,-1),.north) (b42 d) (m-1) (by decide) (by decide) rfl (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b44 (d : Split m) : Tape := put (b43 d) (-3,-4) (1)
def b45 (d : Split m) : Tape := quad (b44 d) ((-2,-4),.east) ((-2,-3),.north) ((-3,-3),.west) ((-3,-4),.south) (2)
def b46 (d : Split m) : Tape := put (b45 d) (-2,-4) (1)
def b47 (d : Split m) : Tape := put (b46 d) (-2,-5) (1)
def b48 (d : Split m) : Tape := put (b47 d) (-1,-5) (1)
def b49 (d : Split m) : Tape := put (b48 d) (-1,-4) (1)
def b50 (d : Split m) : Tape := put (b49 d) (0,-4) (1)
def b51 (d : Split m) : Tape := put (b50 d) (0,-3) (1)
def b52 (d : Split m) : Tape := quad (b51 d) ((1,-3),.east) ((1,-2),.north) ((0,-2),.west) ((0,-3),.south) (m)
def b53 (d : Split m) : Tape := put (b52 d) (1,-3) (1)

def group19 (d : Split m) : List Leg := [⟨((-3,-4),.north),((1,-4),.south),1+4*(2)+1+1+1+1+1+1+4*(m)+1⟩]
theorem load19 (d : Split m) (hc : d.c < m) : Build m (b43 d) (group19 d) (b53 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-3,-4),.north) (b43 d) .right (by decide)
    (by simp [b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 2 <;> (try unfold limit) <;> omega)
  have h1 := cycles m ((-2,-4),.east) ((-2,-3),.north) ((-3,-3),.west) ((-3,-4),.south) (b44 d) (2) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-2,-4),.east) (b45 d) .right (by decide)
    (by simp [b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h3 := Run.step (m:=m) ((-2,-5),.south) (b46 d) .left (by decide)
    (by simp [b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-1,-5),.east) (b47 d) .left (by decide)
    (by simp [b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h5 := Run.step (m:=m) ((-1,-4),.north) (b48 d) .right (by decide)
    (by simp [b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h6 := Run.step (m:=m) ((0,-4),.east) (b49 d) .left (by decide)
    (by simp [b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h7 := Run.step (m:=m) ((0,-3),.north) (b50 d) .right (by decide)
    (by simp [b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h8 := cycles m ((1,-3),.east) ((1,-2),.north) ((0,-2),.west) ((0,-3),.south) (b51 d) (m) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h9 := Run.step (m:=m) ((1,-3),.east) (b52 d) .right (by decide)
    (by simp [b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) (((((((((h0.seq h1).seq h2).seq h3).seq h4).seq h5).seq h6).seq h7).seq h8).seq h9)

def b54 (d : Split m) : Tape := put (put (b53 d) (2,-3) (d.c)) (1,-3) (d.c)

def group20 (d : Split m) : List Leg := List.replicate (d.c) ⟨((2,-3),.north),((1,-4),.south),2⟩
theorem load20 (d : Split m) (hc : d.c < m) : Build m (b53 d) (group20 d) (b54 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := doubles m ((2,-3),.north) ((1,-3),.west) (b53 d) (d.c) (by decide) (by decide) rfl (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b55 (d : Split m) : Tape := put (b54 d) (0,-4) (1)
def b56 (d : Split m) : Tape := put (b55 d) (0,-3) (1)
def b57 (d : Split m) : Tape := put (b56 d) (-1,-3) (1)
def b58 (d : Split m) : Tape := quad (b57 d) ((-1,-2),.north) ((-2,-2),.west) ((-2,-3),.south) ((-1,-3),.east) (m-1)
def b59 (d : Split m) : Tape := put (b58 d) (-1,-2) (1)
def b60 (d : Split m) : Tape := put (b59 d) (-2,-2) (1)
def b61 (d : Split m) : Tape := put (b60 d) (-2,-3) (1)
def b62 (d : Split m) : Tape := quad (b61 d) ((-3,-3),.west) ((-3,-4),.south) ((-2,-4),.east) ((-2,-3),.north) (m-1)
def b63 (d : Split m) : Tape := put (b62 d) (-3,-3) (1)
def b64 (d : Split m) : Tape := put (b63 d) (-3,-2) (1)
def b65 (d : Split m) : Tape := put (b64 d) (-2,-2) (1)
def b66 (d : Split m) : Tape := put (b65 d) (-2,-1) (1)
def b67 (d : Split m) : Tape := quad (b66 d) ((-1,-1),.east) ((-1,0),.north) ((-2,0),.west) ((-2,-1),.south) (m)
def b68 (d : Split m) : Tape := put (b67 d) (-1,-1) (1)
def b69 (d : Split m) : Tape := put (b68 d) (-1,-2) (1)
def b70 (d : Split m) : Tape := put (b69 d) (-2,-2) (1)
def b71 (d : Split m) : Tape := put (b70 d) (-2,-1) (1)
def b72 (d : Split m) : Tape := put (b71 d) (-3,-1) (1)
def b73 (d : Split m) : Tape := put (b72 d) (-3,0) (1)
def b74 (d : Split m) : Tape := put (b73 d) (-4,0) (1)
def b75 (d : Split m) : Tape := put (b74 d) (-4,-1) (1)

def group21 (d : Split m) : List Leg := [⟨((0,-4),.west),((-5,-1),.west),1+1+1+4*(m-1)+1+1+1+4*(m-1)+1+1+1+1+4*(m)+1+1+1+1+1+1+1+1⟩]
theorem load21 (d : Split m) (hc : d.c < m) : Build m (b54 d) (group21 d) (b75 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((0,-4),.west) (b54 d) .right (by decide)
    (by simp [b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h1 := Run.step (m:=m) ((0,-3),.north) (b55 d) .left (by decide)
    (by simp [b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-1,-3),.west) (b56 d) .right (by decide)
    (by simp [b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h3 := cycles m ((-1,-2),.north) ((-2,-2),.west) ((-2,-3),.south) ((-1,-3),.east) (b57 d) (m-1) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-1,-2),.north) (b58 d) .left (by decide)
    (by simp [b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h5 := Run.step (m:=m) ((-2,-2),.west) (b59 d) .left (by decide)
    (by simp [b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h6 := Run.step (m:=m) ((-2,-3),.south) (b60 d) .right (by decide)
    (by simp [b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h7 := cycles m ((-3,-3),.west) ((-3,-4),.south) ((-2,-4),.east) ((-2,-3),.north) (b61 d) (m-1) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h8 := Run.step (m:=m) ((-3,-3),.west) (b62 d) .right (by decide)
    (by simp [b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 2 <;> (try unfold limit) <;> omega)
  have h9 := Run.step (m:=m) ((-3,-2),.north) (b63 d) .right (by decide)
    (by simp [b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h10 := Run.step (m:=m) ((-2,-2),.east) (b64 d) .left (by decide)
    (by simp [b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h11 := Run.step (m:=m) ((-2,-1),.north) (b65 d) .right (by decide)
    (by simp [b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h12 := cycles m ((-1,-1),.east) ((-1,0),.north) ((-2,0),.west) ((-2,-1),.south) (b66 d) (m) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h13 := Run.step (m:=m) ((-1,-1),.east) (b67 d) .right (by decide)
    (by simp [b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h14 := Run.step (m:=m) ((-1,-2),.south) (b68 d) .right (by decide)
    (by simp [b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h15 := Run.step (m:=m) ((-2,-2),.west) (b69 d) .right (by decide)
    (by simp [b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h16 := Run.step (m:=m) ((-2,-1),.north) (b70 d) .left (by decide)
    (by simp [b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h17 := Run.step (m:=m) ((-3,-1),.west) (b71 d) .right (by decide)
    (by simp [b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h18 := Run.step (m:=m) ((-3,0),.north) (b72 d) .left (by decide)
    (by simp [b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h19 := Run.step (m:=m) ((-4,0),.west) (b73 d) .left (by decide)
    (by simp [b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h20 := Run.step (m:=m) ((-4,-1),.south) (b74 d) .right (by decide)
    (by simp [b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((((((((((((((((((((h0.seq h1).seq h2).seq h3).seq h4).seq h5).seq h6).seq h7).seq h8).seq h9).seq h10).seq h11).seq h12).seq h13).seq h14).seq h15).seq h16).seq h17).seq h18).seq h19).seq h20)

def b76 (d : Split m) : Tape := put (put (b75 d) (-4,-2) (2)) (-4,-1) (2)

def group22 (d : Split m) : List Leg := List.replicate (2) ⟨((-4,-2),.east),((-5,-1),.west),2⟩
theorem load22 (d : Split m) (hc : d.c < m) : Build m (b75 d) (group22 d) (b76 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := doubles m ((-4,-2),.east) ((-4,-1),.north) (b75 d) (2) (by decide) (by decide) rfl (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b77 (d : Split m) : Tape := put (b76 d) (-3,-4) (1)
def b78 (d : Split m) : Tape := quad (b77 d) ((-2,-4),.east) ((-2,-3),.north) ((-3,-3),.west) ((-3,-4),.south) (2)
def b79 (d : Split m) : Tape := put (b78 d) (-2,-4) (1)
def b80 (d : Split m) : Tape := quad (b79 d) ((-2,-5),.south) ((-1,-5),.east) ((-1,-4),.north) ((-2,-4),.west) (m-d.b-1)
def b81 (d : Split m) : Tape := put (b80 d) (-2,-5) (1)

def group23 (d : Split m) : List Leg := [⟨((-3,-4),.north),((-3,-5),.west),1+4*(2)+1+4*(m-d.b-1)+1⟩]
theorem load23 (d : Split m) (hc : d.c < m) : Build m (b76 d) (group23 d) (b81 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-3,-4),.north) (b76 d) .right (by decide)
    (by simp [b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 3 <;> (try unfold limit) <;> omega)
  have h1 := cycles m ((-2,-4),.east) ((-2,-3),.north) ((-3,-3),.west) ((-3,-4),.south) (b77 d) (2) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-2,-4),.east) (b78 d) .right (by decide)
    (by simp [b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 2 <;> (try unfold limit) <;> omega)
  have h3 := cycles m ((-2,-5),.south) ((-1,-5),.east) ((-1,-4),.north) ((-2,-4),.west) (b79 d) (m-d.b-1) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-2,-5),.south) (b80 d) .right (by decide)
    (by simp [b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 2 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((((h0.seq h1).seq h2).seq h3).seq h4)

def b82 (d : Split m) : Tape := put (b81 d) (-3,-4) (m-1)

def group24 (d : Split m) : List Leg := List.replicate (m-1) ⟨((-3,-4),.north),((-4,-4),.west),1⟩
theorem load24 (d : Split m) (hc : d.c < m) : Build m (b81 d) (group24 d) (b82 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-3,-4),.north) (b81 d) (m-1) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b83 (d : Split m) : Tape := put (b82 d) (-2,-5) (m-d.b-2)

def group25 (d : Split m) : List Leg := List.replicate (m-d.b-2) ⟨((-2,-5),.north),((-3,-5),.west),1⟩
theorem load25 (d : Split m) (hc : d.c < m) : Build m (b82 d) (group25 d) (b83 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-2,-5),.north) (b82 d) (m-d.b-2) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b84 (d : Split m) : Tape := put (b83 d) (-3,-4) (1)
def b85 (d : Split m) : Tape := put (b84 d) (-2,-4) (1)
def b86 (d : Split m) : Tape := put (b85 d) (-2,-3) (1)
def b87 (d : Split m) : Tape := quad (b86 d) ((-1,-3),.east) ((-1,-2),.north) ((-2,-2),.west) ((-2,-3),.south) (2)
def b88 (d : Split m) : Tape := put (b87 d) (-1,-3) (1)
def b89 (d : Split m) : Tape := put (b88 d) (-1,-4) (1)
def b90 (d : Split m) : Tape := put (b89 d) (0,-4) (1)
def b91 (d : Split m) : Tape := put (b90 d) (0,-3) (1)
def b92 (d : Split m) : Tape := put (b91 d) (1,-3) (1)
def b93 (d : Split m) : Tape := put (b92 d) (1,-2) (1)
def b94 (d : Split m) : Tape := quad (b93 d) ((2,-2),.east) ((2,-1),.north) ((1,-1),.west) ((1,-2),.south) (m)
def b95 (d : Split m) : Tape := put (b94 d) (2,-2) (1)
def b96 (d : Split m) : Tape := quad (b95 d) ((2,-3),.south) ((3,-3),.east) ((3,-2),.north) ((2,-2),.west) (m-d.c)
def b97 (d : Split m) : Tape := put (b96 d) (2,-3) (1)
def b98 (d : Split m) : Tape := put (b97 d) (1,-3) (1)

def group26 (d : Split m) : List Leg := [⟨((-3,-4),.north),((1,-4),.south),1+1+1+4*(2)+1+1+1+1+1+1+4*(m)+1+4*(m-d.c)+1+1⟩]
theorem load26 (d : Split m) (hc : d.c < m) : Build m (b83 d) (group26 d) (b98 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-3,-4),.north) (b83 d) .right (by decide)
    (by simp [b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 4 <;> (try unfold limit) <;> omega)
  have h1 := Run.step (m:=m) ((-2,-4),.east) (b84 d) .left (by decide)
    (by simp [b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-2,-3),.north) (b85 d) .right (by decide)
    (by simp [b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 2 <;> (try unfold limit) <;> omega)
  have h3 := cycles m ((-1,-3),.east) ((-1,-2),.north) ((-2,-2),.west) ((-2,-3),.south) (b86 d) (2) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-1,-3),.east) (b87 d) .right (by decide)
    (by simp [b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h5 := Run.step (m:=m) ((-1,-4),.south) (b88 d) .left (by decide)
    (by simp [b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h6 := Run.step (m:=m) ((0,-4),.east) (b89 d) .left (by decide)
    (by simp [b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h7 := Run.step (m:=m) ((0,-3),.north) (b90 d) .right (by decide)
    (by simp [b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h8 := Run.step (m:=m) ((1,-3),.east) (b91 d) .left (by decide)
    (by simp [b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h9 := Run.step (m:=m) ((1,-2),.north) (b92 d) .right (by decide)
    (by simp [b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h10 := cycles m ((2,-2),.east) ((2,-1),.north) ((1,-1),.west) ((1,-2),.south) (b93 d) (m) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h11 := Run.step (m:=m) ((2,-2),.east) (b94 d) .right (by decide)
    (by simp [b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h12 := cycles m ((2,-3),.south) ((3,-3),.east) ((3,-2),.north) ((2,-2),.west) (b95 d) (m-d.c) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h13 := Run.step (m:=m) ((2,-3),.south) (b96 d) .right (by decide)
    (by simp [b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h14 := Run.step (m:=m) ((1,-3),.west) (b97 d) .left (by decide)
    (by simp [b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((((((((((((((h0.seq h1).seq h2).seq h3).seq h4).seq h5).seq h6).seq h7).seq h8).seq h9).seq h10).seq h11).seq h12).seq h13).seq h14)

def b99 (d : Split m) : Tape := put (put (b98 d) (2,-3) (m-d.c-1)) (1,-3) (m-d.c-1)

def group27 (d : Split m) : List Leg := List.replicate (m-d.c-1) ⟨((2,-3),.north),((1,-4),.south),2⟩
theorem load27 (d : Split m) (hc : d.c < m) : Build m (b98 d) (group27 d) (b99 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := doubles m ((2,-3),.north) ((1,-3),.west) (b98 d) (m-d.c-1) (by decide) (by decide) rfl (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b100 (d : Split m) : Tape := put (b99 d) (-4,-2) (1)
def b101 (d : Split m) : Tape := quad (b100 d) ((-4,-3),.south) ((-3,-3),.east) ((-3,-2),.north) ((-4,-2),.west) (m-d.a-1)
def b102 (d : Split m) : Tape := put (b101 d) (-4,-3) (1)

def group28 (d : Split m) : List Leg := [⟨((-4,-2),.east),((-5,-3),.west),1+4*(m-d.a-1)+1⟩]
theorem load28 (d : Split m) (hc : d.c < m) : Build m (b99 d) (group28 d) (b102 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-4,-2),.east) (b99 d) .right (by decide)
    (by simp [b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  have h1 := cycles m ((-4,-3),.south) ((-3,-3),.east) ((-3,-2),.north) ((-4,-2),.west) (b100 d) (m-d.a-1) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-4,-3),.south) (b101 d) .right (by decide)
    (by simp [b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 2 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((h0.seq h1).seq h2)

def b103 (d : Split m) : Tape := put (b102 d) (-4,-3) (m-d.a-3)

def group29 (d : Split m) : List Leg := List.replicate (m-d.a-3) ⟨((-4,-3),.north),((-5,-3),.west),1⟩
theorem load29 (d : Split m) (hc : d.c < m) : Build m (b102 d) (group29 d) (b103 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := singles m ((-4,-3),.north) (b102 d) (m-d.a-3) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  exact h0

def b104 (d : Split m) : Tape := put (b103 d) (-5,0) (1)
def b105 (d : Split m) : Tape := quad (b104 d) ((-4,0),.east) ((-4,1),.north) ((-5,1),.west) ((-5,0),.south) (m-1)
def b106 (d : Split m) : Tape := put (b105 d) (-4,0) (1)
def b107 (d : Split m) : Tape := quad (b106 d) ((-4,-1),.south) ((-3,-1),.east) ((-3,0),.north) ((-4,0),.west) (m-1)
def b108 (d : Split m) : Tape := put (b107 d) (-4,-1) (1)

def group30 (d : Split m) : List Leg := [⟨((-5,0),.north),((-5,-1),.west),1+4*(m-1)+1+4*(m-1)+1⟩]
theorem load30 (d : Split m) (hc : d.c < m) : Build m (b103 d) (group30 d) (b108 d) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 := Run.step (m:=m) ((-5,0),.north) (b103 d) .right (by decide)
    (by simp [b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h1 := cycles m ((-4,0),.east) ((-4,1),.north) ((-5,1),.west) ((-5,0),.south) (b104 d) (m-1) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h2 := Run.step (m:=m) ((-4,0),.east) (b105 d) .right (by decide)
    (by simp [b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 0 <;> (try unfold limit) <;> omega)
  have h3 := cycles m ((-4,-1),.south) ((-3,-1),.east) ((-3,0),.north) ((-4,0),.west) (b106 d) (m-1) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
    (by refine ⟨by decide, ?_⟩; intro j hj; simp [b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.avoid <;> (try unfold limit) <;> omega)
  have h4 := Run.step (m:=m) ((-4,-1),.south) (b107 d) .right (by decide)
    (by simp [b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, put, quad]; apply Peel.right 1 <;> (try unfold limit) <;> omega)
  exact Build.once (by decide) (by decide) ((((h0.seq h1).seq h2).seq h3).seq h4)

def plan (d : Split m) :=
  (((((group1 d) ++
  ((group2 d) ++
  (group3 d))) ++
  (((group4 d) ++
  (group5 d)) ++
  ((group6 d) ++
  (group7 d)))) ++
  ((((group8 d) ++
  (group9 d)) ++
  ((group10 d) ++
  (group11 d))) ++
  (((group12 d) ++
  (group13 d)) ++
  ((group14 d) ++
  (group15 d))))) ++
  ((((group16 d) ++
  ((group17 d) ++
  (group18 d))) ++
  (((group19 d) ++
  (group20 d)) ++
  ((group21 d) ++
  (group22 d)))) ++
  ((((group23 d) ++
  (group24 d)) ++
  ((group25 d) ++
  (group26 d))) ++
  (((group27 d) ++
  (group28 d)) ++
  ((group29 d) ++
  (group30 d))))))
theorem load (d : Split m) (hc : d.c < m) : Build m (fun _ => 0) (plan d) (b108 d) := by
  exact (((((load1 d hc).join ((load2 d hc).join (load3 d hc))).join (((load4 d hc).join (load5 d hc)).join ((load6 d hc).join (load7 d hc)))).join ((((load8 d hc).join (load9 d hc)).join ((load10 d hc).join (load11 d hc))).join (((load12 d hc).join (load13 d hc)).join ((load14 d hc).join (load15 d hc))))).join ((((load16 d hc).join ((load17 d hc).join (load18 d hc))).join (((load19 d hc).join (load20 d hc)).join ((load21 d hc).join (load22 d hc)))).join ((((load23 d hc).join (load24 d hc)).join ((load25 d hc).join (load26 d hc))).join (((load27 d hc).join (load28 d hc)).join ((load29 d hc).join (load30 d hc))))))


private theorem v0 (d : Split m) (hc : d.c < m) :
    b108 d (-5, 0) = Peel.reduced m (-5, 0) - debit d (-5, 0) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v1 (d : Split m) (hc : d.c < m) :
    b108 d (-5, 1) = Peel.reduced m (-5, 1) - debit d (-5, 1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v2 (d : Split m) (hc : d.c < m) :
    b108 d (-4, -3) = Peel.reduced m (-4, -3) - debit d (-4, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v3 (d : Split m) (hc : d.c < m) :
    b108 d (-4, -2) = Peel.reduced m (-4, -2) - debit d (-4, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v4 (d : Split m) (hc : d.c < m) :
    b108 d (-4, -1) = Peel.reduced m (-4, -1) - debit d (-4, -1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v5 (d : Split m) (hc : d.c < m) :
    b108 d (-4, 0) = Peel.reduced m (-4, 0) - debit d (-4, 0) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v6 (d : Split m) (hc : d.c < m) :
    b108 d (-4, 1) = Peel.reduced m (-4, 1) - debit d (-4, 1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v7 (d : Split m) (hc : d.c < m) :
    b108 d (-3, -4) = Peel.reduced m (-3, -4) - debit d (-3, -4) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v8 (d : Split m) (hc : d.c < m) :
    b108 d (-3, -3) = Peel.reduced m (-3, -3) - debit d (-3, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v9 (d : Split m) (hc : d.c < m) :
    b108 d (-3, -2) = Peel.reduced m (-3, -2) - debit d (-3, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v10 (d : Split m) (hc : d.c < m) :
    b108 d (-3, -1) = Peel.reduced m (-3, -1) - debit d (-3, -1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v11 (d : Split m) (hc : d.c < m) :
    b108 d (-3, 0) = Peel.reduced m (-3, 0) - debit d (-3, 0) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v12 (d : Split m) (hc : d.c < m) :
    b108 d (-2, -5) = Peel.reduced m (-2, -5) - debit d (-2, -5) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v13 (d : Split m) (hc : d.c < m) :
    b108 d (-2, -4) = Peel.reduced m (-2, -4) - debit d (-2, -4) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v14 (d : Split m) (hc : d.c < m) :
    b108 d (-2, -3) = Peel.reduced m (-2, -3) - debit d (-2, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v15 (d : Split m) (hc : d.c < m) :
    b108 d (-2, -2) = Peel.reduced m (-2, -2) - debit d (-2, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v16 (d : Split m) (hc : d.c < m) :
    b108 d (-2, -1) = Peel.reduced m (-2, -1) - debit d (-2, -1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v17 (d : Split m) (hc : d.c < m) :
    b108 d (-2, 0) = Peel.reduced m (-2, 0) - debit d (-2, 0) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v18 (d : Split m) (hc : d.c < m) :
    b108 d (-1, -5) = Peel.reduced m (-1, -5) - debit d (-1, -5) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v19 (d : Split m) (hc : d.c < m) :
    b108 d (-1, -4) = Peel.reduced m (-1, -4) - debit d (-1, -4) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v20 (d : Split m) (hc : d.c < m) :
    b108 d (-1, -3) = Peel.reduced m (-1, -3) - debit d (-1, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v21 (d : Split m) (hc : d.c < m) :
    b108 d (-1, -2) = Peel.reduced m (-1, -2) - debit d (-1, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v22 (d : Split m) (hc : d.c < m) :
    b108 d (-1, -1) = Peel.reduced m (-1, -1) - debit d (-1, -1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v23 (d : Split m) (hc : d.c < m) :
    b108 d (-1, 0) = Peel.reduced m (-1, 0) - debit d (-1, 0) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v24 (d : Split m) (hc : d.c < m) :
    b108 d (0, -4) = Peel.reduced m (0, -4) - debit d (0, -4) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v25 (d : Split m) (hc : d.c < m) :
    b108 d (0, -3) = Peel.reduced m (0, -3) - debit d (0, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v26 (d : Split m) (hc : d.c < m) :
    b108 d (0, -2) = Peel.reduced m (0, -2) - debit d (0, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v27 (d : Split m) (hc : d.c < m) :
    b108 d (1, -3) = Peel.reduced m (1, -3) - debit d (1, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v28 (d : Split m) (hc : d.c < m) :
    b108 d (1, -2) = Peel.reduced m (1, -2) - debit d (1, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v29 (d : Split m) (hc : d.c < m) :
    b108 d (1, -1) = Peel.reduced m (1, -1) - debit d (1, -1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v30 (d : Split m) (hc : d.c < m) :
    b108 d (2, -3) = Peel.reduced m (2, -3) - debit d (2, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v31 (d : Split m) (hc : d.c < m) :
    b108 d (2, -2) = Peel.reduced m (2, -2) - debit d (2, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v32 (d : Split m) (hc : d.c < m) :
    b108 d (2, -1) = Peel.reduced m (2, -1) - debit d (2, -1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v33 (d : Split m) (hc : d.c < m) :
    b108 d (3, -3) = Peel.reduced m (3, -3) - debit d (3, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v34 (d : Split m) (hc : d.c < m) :
    b108 d (3, -2) = Peel.reduced m (3, -2) - debit d (3, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

theorem same (d : Split m) (hc : d.c < m) :
    b108 d = Boundary.b111 d := by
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
  simp [b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34]

theorem aligned_plan (d : Split m) : Good (plan d) := by
  unfold Good
  simp only [plan,List.mem_append,or_assoc]
  intro z h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem prepare (d : Split m) (hc : d.c < m) :
    Build m (fun _ => 0) (plan d) (Boundary.b111 d) ∧ Good (plan d) ∧
    bill (fun z => if z.inlet = ((-1,-5),.west) then 1 else 0) (plan d) = m+1 ∧
    bill (fun z => if z.inlet = ((0,-4),.west) then 1 else 0) (plan d) = m+1 ∧
    (plan d).length = 12*(m+2)-11 := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  refine ⟨same d hc ▸ load d hc, aligned_plan d, ?_, ?_, ?_⟩
  all_goals
    simp only [plan,combine,List.length_append]
    simp only [group1, group2, group3, group4, group5, group6, group7, group8, group9, group10, group11, group12, group13, group14, group15, group16, group17, group18, group19, group20, group21, group22, group23, group24, group25, group26, group27, group28, group29, group30,multiply,List.length_replicate,List.length_cons,List.length_nil]
    simp [bill] <;> omega

#print axioms prepare
end TurmiteLean.Highways.SingleRight.Second.Atlas.Boundary.Ports00
