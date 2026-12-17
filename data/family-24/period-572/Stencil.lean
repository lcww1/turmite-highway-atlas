import OneGate

/-! A coordinate description of the entire entrance. The three free
counts act on disjoint 2 by 2 squares. All unlisted cells on the
protected rays are constrained to zero. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Peel
open Multiplicity Lift Reachability Readout
variable {m : Nat}
set_option maxRecDepth 60000
set_option maxHeartbeats 24000000

def square (x y : Int) (p : Cell) :=
  (p.1 = x ∨ p.1 = x+1) ∧ (p.2 = y ∨ p.2 = y+1)

instance (x y : Int) (p : Cell) : Decidable (square x y p) := by unfold square; infer_instance

def debit (d : Split m) (p : Cell) : Nat :=
  if 5 ≤ p.1 then 0 else
  if square (-4) (-3) p then d.a else
  if square (-2) (-5) p then d.b else
  if square 2 (-3) p then d.c else 0

def full (m : Nat) (p : Cell) : Nat :=
  if 5 ≤ p.1 then 0 else
  if p = (-5, 0) then 2*(m+2)-4 else
  if p = (-5, 1) then 1*(m+2)-3 else
  if p = (-4, -3) then 4*(m+2)-6 else
  if p = (-4, -2) then 3*(m+2)-4 else
  if p = (-4, -1) then 2*(m+2)-1 else
  if p = (-4, 0) then 2*(m+2)-4 else
  if p = (-4, 1) then 1*(m+2)-3 else
  if p = (-3, -4) then 5*(m+2)-1 else
  if p = (-3, -3) then 4*(m+2)-2 else
  if p = (-3, -2) then 3*(m+2)-4 else
  if p = (-3, -1) then 2*(m+2)-4 else
  if p = (-3, 0) then 1*(m+2)-2 else
  if p = (-2, -5) then 4*(m+2)-5 else
  if p = (-2, -4) then 4*(m+2)-3 else
  if p = (-2, -3) then 4*(m+2)-2 else
  if p = (-2, -2) then 3*(m+2)-1 else
  if p = (-2, -1) then 2*(m+2)-1 else
  if p = (-2, 0) then 1*(m+2)-2 else
  if p = (-1, -5) then 3*(m+2)-3 else
  if p = (-1, -4) then 3*(m+2)-3 else
  if p = (-1, -3) then 3*(m+2)-4 else
  if p = (-1, -2) then 3*(m+2)-4 else
  if p = (-1, -1) then 2*(m+2)-2 else
  if p = (-1, 0) then 2*(m+2)-3 else
  if p = (-1, 1) then 1*(m+2)-2 else
  if p = (0, -4) then 2*(m+2)-0 else
  if p = (0, -3) then 2*(m+2)-1 else
  if p = (0, -2) then 2*(m+2)-4 else
  if p = (0, -1) then 1*(m+2)-2 else
  if p = (0, 0) then 1*(m+2)-2 else
  if p = (0, 1) then 1*(m+2)-2 else
  if p = (1, -3) then 2*(m+2)-1 else
  if p = (1, -2) then 2*(m+2)-2 else
  if p = (1, -1) then 1*(m+2)-2 else
  if p = (2, -3) then 2*(m+2)-3 else
  if p = (2, -2) then 2*(m+2)-3 else
  if p = (2, -1) then 1*(m+2)-2 else
  if p = (3, -3) then 1*(m+2)-2 else
  if p = (3, -2) then 1*(m+2)-2 else
  0

def reduced (m : Nat) (p : Cell) : Nat :=
  if 5 ≤ p.1 then 0 else
  if p = (-5, 0) then 2*(m+2)-4 else
  if p = (-5, 1) then 1*(m+2)-3 else
  if p = (-4, -3) then 4*(m+2)-6 else
  if p = (-4, -2) then 3*(m+2)-4 else
  if p = (-4, -1) then 2*(m+2)-1 else
  if p = (-4, 0) then 2*(m+2)-4 else
  if p = (-4, 1) then 1*(m+2)-3 else
  if p = (-3, -4) then 5*(m+2)-1 else
  if p = (-3, -3) then 4*(m+2)-2 else
  if p = (-3, -2) then 3*(m+2)-4 else
  if p = (-3, -1) then 2*(m+2)-4 else
  if p = (-3, 0) then 1*(m+2)-2 else
  if p = (-2, -5) then 4*(m+2)-5 else
  if p = (-2, -4) then 4*(m+2)-3 else
  if p = (-2, -3) then 3*(m+2)+1 else
  if p = (-2, -2) then 2*(m+2)+1 else
  if p = (-2, -1) then 2*(m+2)-2 else
  if p = (-2, 0) then 1*(m+2)-2 else
  if p = (-1, -5) then 3*(m+2)-3 else
  if p = (-1, -4) then 3*(m+2)-3 else
  if p = (-1, -3) then 2*(m+2)-1 else
  if p = (-1, -2) then 1*(m+2)+1 else
  if p = (-1, -1) then 1*(m+2)-1 else
  if p = (-1, 0) then 1*(m+2)-2 else
  if p = (0, -4) then 2*(m+2)-0 else
  if p = (0, -3) then 2*(m+2)-1 else
  if p = (0, -2) then 1*(m+2)-2 else
  if p = (1, -3) then 2*(m+2)-2 else
  if p = (1, -2) then 2*(m+2)-3 else
  if p = (1, -1) then 1*(m+2)-2 else
  if p = (2, -3) then 2*(m+2)-4 else
  if p = (2, -2) then 2*(m+2)-3 else
  if p = (2, -1) then 1*(m+2)-2 else
  if p = (3, -3) then 1*(m+2)-2 else
  if p = (3, -2) then 1*(m+2)-2 else
  0

def MatchesField (d : Split m) (p : Cell) : Prop :=
  prior d p + debit d p = full m p ∧ s14 d p + debit d p = reduced m p

private theorem at0 (d : Split m) : MatchesField d (3, -3) := by
  have r : coefficients (3, -3) = (0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 1) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (3, -3)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at1 (d : Split m) : MatchesField d (4, -2) := by
  have r : coefficients (4, -2) = (0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 3, 1) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (4, -2)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at2 (d : Split m) : MatchesField d (2, -3) := by
  have r : coefficients (2, -3) = (0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 7, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (2, -3)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at3 (d : Split m) : MatchesField d (3, -2) := by
  have r : coefficients (3, -2) = (1, 0, 0, 0, 2, 0, 0, 0, 0, 1, 7, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (3, -2)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at4 (d : Split m) : MatchesField d (4, -1) := by
  have r : coefficients (4, -1) = (0, 0, 0, 0, 2, 1, 0, 0, 0, 2, 7, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (4, -1)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at5 (d : Split m) : MatchesField d (-1, -5) := by
  have r : coefficients (-1, -5) = (0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 12, 3) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-1, -5)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at6 (d : Split m) : MatchesField d (0, -4) := by
  have r : coefficients (0, -4) = (1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 12, 3) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (0, -4)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at7 (d : Split m) : MatchesField d (1, -3) := by
  have r : coefficients (1, -3) = (1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 12, 3) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (1, -3)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at8 (d : Split m) : MatchesField d (2, -2) := by
  have r : coefficients (2, -2) = (3, 0, 0, 1, 1, 1, 0, 0, 1, 0, 12, 3) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (2, -2)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at9 (d : Split m) : MatchesField d (3, -1) := by
  have r : coefficients (3, -1) = (3, 1, 0, 1, 1, 3, 0, 0, 1, 1, 12, 3) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (3, -1)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at10 (d : Split m) : MatchesField d (4, 0) := by
  have r : coefficients (4, 0) = (3, 0, 0, 1, 1, 3, 1, 0, 1, 1, 12, 3) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (4, 0)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at11 (d : Split m) : MatchesField d (-2, -5) := by
  have r : coefficients (-2, -5) = (0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-2, -5)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at12 (d : Split m) : MatchesField d (-1, -4) := by
  have r : coefficients (-1, -4) = (2, 0, 0, 2, 0, 0, 0, 0, 1, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-1, -4)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at13 (d : Split m) : MatchesField d (0, -3) := by
  have r : coefficients (0, -3) = (2, 0, 0, 2, 0, 2, 0, 0, 2, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (0, -3)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at14 (d : Split m) : MatchesField d (1, -2) := by
  have r : coefficients (1, -2) = (3, 0, 0, 2, 0, 2, 0, 0, 2, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (1, -2)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at15 (d : Split m) : MatchesField d (2, -1) := by
  have r : coefficients (2, -1) = (5, 1, 0, 2, 0, 3, 0, 0, 2, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (2, -1)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at16 (d : Split m) : MatchesField d (3, 0) := by
  have r : coefficients (3, 0) = (4, 1, 0, 2, 0, 5, 1, 0, 2, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (3, 0)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at17 (d : Split m) : MatchesField d (4, 1) := by
  have r : coefficients (4, 1) = (5, 1, 0, 2, 0, 4, 1, 0, 2, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (4, 1)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at18 (d : Split m) : MatchesField d (-2, -4) := by
  have r : coefficients (-2, -4) = (2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 21, 5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-2, -4)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at19 (d : Split m) : MatchesField d (-1, -3) := by
  have r : coefficients (-1, -3) = (5, 0, 0, 1, 0, 2, 1, 0, 1, 0, 21, 5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-1, -3)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at20 (d : Split m) : MatchesField d (0, -2) := by
  have r : coefficients (0, -2) = (5, 2, 0, 1, 0, 5, 0, 0, 1, 0, 21, 5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (0, -2)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at21 (d : Split m) : MatchesField d (1, -1) := by
  have r : coefficients (1, -1) = (6, 1, 0, 1, 0, 5, 2, 0, 1, 0, 21, 5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (1, -1)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at22 (d : Split m) : MatchesField d (2, 0) := by
  have r : coefficients (2, 0) = (6, 3, 0, 1, 0, 6, 1, 0, 1, 0, 21, 5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (2, 0)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at23 (d : Split m) : MatchesField d (3, 1) := by
  have r : coefficients (3, 1) = (6, 1, 0, 1, 0, 6, 3, 0, 1, 0, 21, 5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (3, 1)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at24 (d : Split m) : MatchesField d (4, 2) := by
  have r : coefficients (4, 2) = (6, 3, 0, 1, 0, 6, 1, 0, 1, 0, 21, 5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (4, 2)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at25 (d : Split m) : MatchesField d (-3, -4) := by
  have r : coefficients (-3, -4) = (1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 27, 6) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-3, -4)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at26 (d : Split m) : MatchesField d (-2, -3) := by
  have r : coefficients (-2, -3) = (4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 27, 6) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-2, -3)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at27 (d : Split m) : MatchesField d (-1, -2) := by
  have r : coefficients (-1, -2) = (6, 2, 0, 0, 0, 4, 1, 0, 0, 0, 27, 6) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-1, -2)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at28 (d : Split m) : MatchesField d (0, -1) := by
  have r : coefficients (0, -1) = (8, 3, 0, 0, 0, 6, 2, 0, 0, 0, 27, 6) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (0, -1)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at29 (d : Split m) : MatchesField d (1, 0) := by
  have r : coefficients (1, 0) = (7, 3, 0, 0, 0, 8, 3, 0, 0, 0, 27, 6) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (1, 0)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at30 (d : Split m) : MatchesField d (2, 1) := by
  have r : coefficients (2, 1) = (8, 3, 0, 0, 0, 7, 3, 0, 0, 0, 27, 6) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (2, 1)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at31 (d : Split m) : MatchesField d (3, 2) := by
  have r : coefficients (3, 2) = (7, 3, 0, 0, 0, 8, 3, 0, 0, 0, 27, 6) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (3, 2)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at32 (d : Split m) : MatchesField d (4, 3) := by
  have r : coefficients (4, 3) = (8, 3, 0, 0, 0, 7, 3, 0, 0, 0, 27, 6) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (4, 3)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at33 (d : Split m) : MatchesField d (-3, -3) := by
  have r : coefficients (-3, -3) = (1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 21, 5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-3, -3)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at34 (d : Split m) : MatchesField d (-2, -2) := by
  have r : coefficients (-2, -2) = (4, 0, 1, 0, 0, 1, 1, 1, 0, 0, 21, 5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-2, -2)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at35 (d : Split m) : MatchesField d (-1, -1) := by
  have r : coefficients (-1, -1) = (5, 2, 1, 0, 0, 4, 0, 1, 0, 0, 21, 5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-1, -1)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at36 (d : Split m) : MatchesField d (0, 0) := by
  have r : coefficients (0, 0) = (7, 1, 1, 0, 0, 5, 2, 1, 0, 0, 21, 5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (0, 0)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at37 (d : Split m) : MatchesField d (1, 1) := by
  have r : coefficients (1, 1) = (6, 3, 1, 0, 0, 7, 1, 1, 0, 0, 21, 5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (1, 1)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at38 (d : Split m) : MatchesField d (2, 2) := by
  have r : coefficients (2, 2) = (7, 1, 1, 0, 0, 6, 3, 1, 0, 0, 21, 5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (2, 2)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at39 (d : Split m) : MatchesField d (3, 3) := by
  have r : coefficients (3, 3) = (6, 3, 1, 0, 0, 7, 1, 1, 0, 0, 21, 5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (3, 3)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at40 (d : Split m) : MatchesField d (4, 4) := by
  have r : coefficients (4, 4) = (7, 1, 1, 0, 0, 6, 3, 1, 0, 0, 21, 5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (4, 4)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at41 (d : Split m) : MatchesField d (-4, -3) := by
  have r : coefficients (-4, -3) = (1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-4, -3)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at42 (d : Split m) : MatchesField d (-3, -2) := by
  have r : coefficients (-3, -2) = (3, 0, 2, 0, 0, 1, 0, 1, 0, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-3, -2)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at43 (d : Split m) : MatchesField d (-2, -1) := by
  have r : coefficients (-2, -1) = (3, 0, 2, 0, 0, 3, 0, 2, 0, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-2, -1)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at44 (d : Split m) : MatchesField d (-1, 0) := by
  have r : coefficients (-1, 0) = (5, 0, 2, 0, 0, 3, 0, 2, 0, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-1, 0)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at45 (d : Split m) : MatchesField d (0, 1) := by
  have r : coefficients (0, 1) = (5, 1, 2, 0, 0, 5, 0, 2, 0, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (0, 1)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at46 (d : Split m) : MatchesField d (1, 2) := by
  have r : coefficients (1, 2) = (6, 1, 2, 0, 0, 5, 1, 2, 0, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (1, 2)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at47 (d : Split m) : MatchesField d (2, 3) := by
  have r : coefficients (2, 3) = (5, 1, 2, 0, 0, 6, 1, 2, 0, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (2, 3)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at48 (d : Split m) : MatchesField d (3, 4) := by
  have r : coefficients (3, 4) = (6, 1, 2, 0, 0, 5, 1, 2, 0, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (3, 4)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at49 (d : Split m) : MatchesField d (4, 5) := by
  have r : coefficients (4, 5) = (5, 1, 2, 0, 0, 6, 1, 2, 0, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (4, 5)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at50 (d : Split m) : MatchesField d (-4, -2) := by
  have r : coefficients (-4, -2) = (1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 12, 3) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-4, -2)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at51 (d : Split m) : MatchesField d (-3, -1) := by
  have r : coefficients (-3, -1) = (5, 0, 1, 0, 0, 1, 0, 1, 0, 0, 12, 3) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-3, -1)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at52 (d : Split m) : MatchesField d (-2, 0) := by
  have r : coefficients (-2, 0) = (2, 1, 1, 0, 0, 5, 0, 1, 0, 0, 12, 3) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-2, 0)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at53 (d : Split m) : MatchesField d (-1, 1) := by
  have r : coefficients (-1, 1) = (5, 0, 1, 0, 0, 2, 1, 1, 0, 0, 12, 3) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-1, 1)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at54 (d : Split m) : MatchesField d (0, 2) := by
  have r : coefficients (0, 2) = (3, 2, 1, 0, 0, 5, 0, 1, 0, 0, 12, 3) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (0, 2)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at55 (d : Split m) : MatchesField d (1, 3) := by
  have r : coefficients (1, 3) = (5, 0, 1, 0, 0, 3, 2, 1, 0, 0, 12, 3) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (1, 3)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at56 (d : Split m) : MatchesField d (2, 4) := by
  have r : coefficients (2, 4) = (3, 2, 1, 0, 0, 5, 0, 1, 0, 0, 12, 3) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (2, 4)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at57 (d : Split m) : MatchesField d (3, 5) := by
  have r : coefficients (3, 5) = (5, 0, 1, 0, 0, 3, 2, 1, 0, 0, 12, 3) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (3, 5)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at58 (d : Split m) : MatchesField d (4, 6) := by
  have r : coefficients (4, 6) = (3, 2, 1, 0, 0, 5, 0, 1, 0, 0, 12, 3) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (4, 6)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at59 (d : Split m) : MatchesField d (-4, -1) := by
  have r : coefficients (-4, -1) = (3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-4, -1)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at60 (d : Split m) : MatchesField d (-3, 0) := by
  have r : coefficients (-3, 0) = (4, 1, 0, 0, 0, 3, 0, 0, 0, 0, 12, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-3, 0)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at61 (d : Split m) : MatchesField d (-2, 1) := by
  have r : coefficients (-2, 1) = (4, 1, 0, 0, 0, 4, 1, 0, 0, 0, 12, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-2, 1)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at62 (d : Split m) : MatchesField d (-1, 2) := by
  have r : coefficients (-1, 2) = (4, 1, 0, 0, 0, 4, 1, 0, 0, 0, 12, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-1, 2)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at63 (d : Split m) : MatchesField d (0, 3) := by
  have r : coefficients (0, 3) = (4, 1, 0, 0, 0, 4, 1, 0, 0, 0, 12, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (0, 3)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at64 (d : Split m) : MatchesField d (1, 4) := by
  have r : coefficients (1, 4) = (4, 1, 0, 0, 0, 4, 1, 0, 0, 0, 12, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (1, 4)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at65 (d : Split m) : MatchesField d (2, 5) := by
  have r : coefficients (2, 5) = (4, 1, 0, 0, 0, 4, 1, 0, 0, 0, 12, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (2, 5)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at66 (d : Split m) : MatchesField d (3, 6) := by
  have r : coefficients (3, 6) = (4, 1, 0, 0, 0, 4, 1, 0, 0, 0, 12, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (3, 6)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at67 (d : Split m) : MatchesField d (4, 7) := by
  have r : coefficients (4, 7) = (4, 1, 0, 0, 0, 4, 1, 0, 0, 0, 12, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (4, 7)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at68 (d : Split m) : MatchesField d (-4, 0) := by
  have r : coefficients (-4, 0) = (5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-4, 0)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at69 (d : Split m) : MatchesField d (-3, 1) := by
  have r : coefficients (-3, 1) = (2, 2, 0, 0, 0, 5, 0, 0, 0, 0, 11, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-3, 1)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at70 (d : Split m) : MatchesField d (-2, 2) := by
  have r : coefficients (-2, 2) = (5, 0, 0, 0, 0, 2, 2, 0, 0, 0, 11, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-2, 2)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at71 (d : Split m) : MatchesField d (-1, 3) := by
  have r : coefficients (-1, 3) = (2, 2, 0, 0, 0, 5, 0, 0, 0, 0, 11, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-1, 3)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at72 (d : Split m) : MatchesField d (0, 4) := by
  have r : coefficients (0, 4) = (5, 0, 0, 0, 0, 2, 2, 0, 0, 0, 11, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (0, 4)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at73 (d : Split m) : MatchesField d (1, 5) := by
  have r : coefficients (1, 5) = (2, 2, 0, 0, 0, 5, 0, 0, 0, 0, 11, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (1, 5)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at74 (d : Split m) : MatchesField d (2, 6) := by
  have r : coefficients (2, 6) = (5, 0, 0, 0, 0, 2, 2, 0, 0, 0, 11, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (2, 6)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at75 (d : Split m) : MatchesField d (3, 7) := by
  have r : coefficients (3, 7) = (2, 2, 0, 0, 0, 5, 0, 0, 0, 0, 11, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (3, 7)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at76 (d : Split m) : MatchesField d (4, 8) := by
  have r : coefficients (4, 8) = (5, 0, 0, 0, 0, 2, 2, 0, 0, 0, 11, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (4, 8)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at77 (d : Split m) : MatchesField d (-5, 0) := by
  have r : coefficients (-5, 0) = (1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-5, 0)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at78 (d : Split m) : MatchesField d (-4, 1) := by
  have r : coefficients (-4, 1) = (2, 1, 0, 0, 0, 1, 0, 0, 0, 0, 7, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-4, 1)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at79 (d : Split m) : MatchesField d (-3, 2) := by
  have r : coefficients (-3, 2) = (1, 1, 0, 0, 0, 2, 1, 0, 0, 0, 7, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-3, 2)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at80 (d : Split m) : MatchesField d (-2, 3) := by
  have r : coefficients (-2, 3) = (2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 7, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-2, 3)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at81 (d : Split m) : MatchesField d (-1, 4) := by
  have r : coefficients (-1, 4) = (1, 1, 0, 0, 0, 2, 1, 0, 0, 0, 7, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-1, 4)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at82 (d : Split m) : MatchesField d (0, 5) := by
  have r : coefficients (0, 5) = (2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 7, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (0, 5)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at83 (d : Split m) : MatchesField d (1, 6) := by
  have r : coefficients (1, 6) = (1, 1, 0, 0, 0, 2, 1, 0, 0, 0, 7, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (1, 6)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at84 (d : Split m) : MatchesField d (2, 7) := by
  have r : coefficients (2, 7) = (2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 7, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (2, 7)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at85 (d : Split m) : MatchesField d (3, 8) := by
  have r : coefficients (3, 8) = (1, 1, 0, 0, 0, 2, 1, 0, 0, 0, 7, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (3, 8)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at86 (d : Split m) : MatchesField d (4, 9) := by
  have r : coefficients (4, 9) = (2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 7, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (4, 9)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at87 (d : Split m) : MatchesField d (-5, 1) := by
  have r : coefficients (-5, 1) = (1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-5, 1)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at88 (d : Split m) : MatchesField d (-4, 2) := by
  have r : coefficients (-4, 2) = (0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 3, 1) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-4, 2)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at89 (d : Split m) : MatchesField d (-3, 3) := by
  have r : coefficients (-3, 3) = (1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 1) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-3, 3)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at90 (d : Split m) : MatchesField d (-2, 4) := by
  have r : coefficients (-2, 4) = (0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 3, 1) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-2, 4)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at91 (d : Split m) : MatchesField d (-1, 5) := by
  have r : coefficients (-1, 5) = (1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 1) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (-1, 5)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at92 (d : Split m) : MatchesField d (0, 6) := by
  have r : coefficients (0, 6) = (0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 3, 1) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (0, 6)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at93 (d : Split m) : MatchesField d (1, 7) := by
  have r : coefficients (1, 7) = (1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 1) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (1, 7)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at94 (d : Split m) : MatchesField d (2, 8) := by
  have r : coefficients (2, 8) = (0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 3, 1) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (2, 8)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at95 (d : Split m) : MatchesField d (3, 9) := by
  have r : coefficients (3, 9) = (1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 1) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (3, 9)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

private theorem at96 (d : Split m) : MatchesField d (4, 10) := by
  have r : coefficients (4, 10) = (0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 3, 1) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  have x := d.aa
  have y := d.bb
  have z := d.cc
  have step := lift_eq d (4, 10)
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip] at step
  simp [MatchesField,full,reduced,debit,square,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase]
  omega

theorem stencil (d : Split m) (p : Cell) (hp : zone p) : MatchesField d p := by
  by_cases h : 5 ≤ p.1
  · have z := (Lift.clear d p h).1
    simp [MatchesField,full,reduced,debit,h,s14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, four, erase,z]
  rcases p with ⟨x,y⟩
  obtain ⟨a,b,l⟩ := hp
  dsimp at a b l h
  have branch : y = x+(-6) ∨ y = x+(-5) ∨ y = x+(-4) ∨ y = x+(-3) ∨ y = x+(-2) ∨ y = x+(-1) ∨ y = x+(0) ∨ y = x+(1) ∨ y = x+(2) ∨ y = x+(3) ∨ y = x+(4) ∨ y = x+(5) ∨ y = x+(6) := by omega
  rcases branch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have offset : x+(-6)-x = -6 := by omega
    rw [offset, show lower (-6) = 3 by decide] at l
    have positions : x = 3 ∨ x = 4 := by omega
    rcases positions with rfl | rfl
    · exact at0 d
    · exact at1 d
  · have offset : x+(-5)-x = -5 := by omega
    rw [offset, show lower (-5) = 2 by decide] at l
    have positions : x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases positions with rfl | rfl | rfl
    · exact at2 d
    · exact at3 d
    · exact at4 d
  · have offset : x+(-4)-x = -4 := by omega
    rw [offset, show lower (-4) = -1 by decide] at l
    have positions : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases positions with rfl | rfl | rfl | rfl | rfl | rfl
    · exact at5 d
    · exact at6 d
    · exact at7 d
    · exact at8 d
    · exact at9 d
    · exact at10 d
  · have offset : x+(-3)-x = -3 := by omega
    rw [offset, show lower (-3) = -2 by decide] at l
    have positions : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact at11 d
    · exact at12 d
    · exact at13 d
    · exact at14 d
    · exact at15 d
    · exact at16 d
    · exact at17 d
  · have offset : x+(-2)-x = -2 := by omega
    rw [offset, show lower (-2) = -2 by decide] at l
    have positions : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact at18 d
    · exact at19 d
    · exact at20 d
    · exact at21 d
    · exact at22 d
    · exact at23 d
    · exact at24 d
  · have offset : x+(-1)-x = -1 := by omega
    rw [offset, show lower (-1) = -3 by decide] at l
    have positions : x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact at25 d
    · exact at26 d
    · exact at27 d
    · exact at28 d
    · exact at29 d
    · exact at30 d
    · exact at31 d
    · exact at32 d
  · have offset : x+(0)-x = 0 := by omega
    rw [offset, show lower (0) = -3 by decide] at l
    have positions : x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact at33 d
    · exact at34 d
    · exact at35 d
    · exact at36 d
    · exact at37 d
    · exact at38 d
    · exact at39 d
    · exact at40 d
  · have offset : x+(1)-x = 1 := by omega
    rw [offset, show lower (1) = -4 by decide] at l
    have positions : x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact at41 d
    · exact at42 d
    · exact at43 d
    · exact at44 d
    · exact at45 d
    · exact at46 d
    · exact at47 d
    · exact at48 d
    · exact at49 d
  · have offset : x+(2)-x = 2 := by omega
    rw [offset, show lower (2) = -4 by decide] at l
    have positions : x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact at50 d
    · exact at51 d
    · exact at52 d
    · exact at53 d
    · exact at54 d
    · exact at55 d
    · exact at56 d
    · exact at57 d
    · exact at58 d
  · have offset : x+(3)-x = 3 := by omega
    rw [offset, show lower (3) = -4 by decide] at l
    have positions : x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact at59 d
    · exact at60 d
    · exact at61 d
    · exact at62 d
    · exact at63 d
    · exact at64 d
    · exact at65 d
    · exact at66 d
    · exact at67 d
  · have offset : x+(4)-x = 4 := by omega
    rw [offset, show lower (4) = -4 by decide] at l
    have positions : x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact at68 d
    · exact at69 d
    · exact at70 d
    · exact at71 d
    · exact at72 d
    · exact at73 d
    · exact at74 d
    · exact at75 d
    · exact at76 d
  · have offset : x+(5)-x = 5 := by omega
    rw [offset, show lower (5) = -5 by decide] at l
    have positions : x = -5 ∨ x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact at77 d
    · exact at78 d
    · exact at79 d
    · exact at80 d
    · exact at81 d
    · exact at82 d
    · exact at83 d
    · exact at84 d
    · exact at85 d
    · exact at86 d
  · have offset : x+(6)-x = 6 := by omega
    rw [offset, show lower (6) = -5 by decide] at l
    have positions : x = -5 ∨ x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact at87 d
    · exact at88 d
    · exact at89 d
    · exact at90 d
    · exact at91 d
    · exact at92 d
    · exact at93 d
    · exact at94 d
    · exact at95 d
    · exact at96 d

/-- The final target expressed without any traversal simulation. -/
def conditionAt (d : Split m) (w : Word) (U : Nat) (F : Frame) :=
  (orbit w U).cell = F.place (2,-3) ∧ (orbit w U).heading = F.dir .north ∧
  ∀ p, zone p → FreeTurn.count w (F.place p) U + debit d p = reduced m p

theorem construct (d : Split m) (w : Word) :
    (∃ T F, AlignedWalk w d T F) ↔ Compatible m w ∧ ∃ U F, conditionAt (chooseC d) w U F := by
  rw [one_gate]
  constructor
  · rintro ⟨c,U,F,h⟩
    refine ⟨c,U,F,h.cell,h.face,?_⟩
    intro p hp
    rw [h.visits p hp]
    exact (stencil _ _ hp).2
  · rintro ⟨c,U,F,a,b,h⟩
    refine ⟨c,U,F,a,b,?_⟩
    intro p hp
    exact Nat.add_right_cancel ((h p hp).trans (stencil _ _ hp).2.symm)

#print axioms stencil
#print axioms construct
end TurmiteLean.Highways.SingleRight.Second.Atlas.Peel
