import Readout

/-! The 23 prior-departure values used to reverse both possible approaches.
All formulas are checked by reduction of the traversal weights. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Peel
open Multiplicity Lift Reachability Readout
variable {m : Nat}
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem value0 (d : Split m) : prior d (-1, 0) = 2*(m+2)-3 := by
  have r : coefficients (-1, 0) = (5, 0, 2, 0, 0, 3, 0, 2, 0, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

theorem value1 (d : Split m) : prior d (-1, 1) = 1*(m+2)-2 := by
  have r : coefficients (-1, 1) = (5, 0, 1, 0, 0, 2, 1, 1, 0, 0, 12, 3) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

theorem value2 (d : Split m) : prior d (0, 1) = 1*(m+2)-2 := by
  have r : coefficients (0, 1) = (5, 1, 2, 0, 0, 5, 0, 2, 0, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

theorem value3 (d : Split m) : prior d (0, 0) = 1*(m+2)-2 := by
  have r : coefficients (0, 0) = (7, 1, 1, 0, 0, 5, 2, 1, 0, 0, 21, 5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

theorem value4 (d : Split m) : prior d (-1, -1) = 2*(m+2)-2 := by
  have r : coefficients (-1, -1) = (5, 2, 1, 0, 0, 4, 0, 1, 0, 0, 21, 5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

theorem value5 (d : Split m) : prior d (-2, -1) = 2*(m+2)-1 := by
  have r : coefficients (-2, -1) = (3, 0, 2, 0, 0, 3, 0, 2, 0, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

theorem value6 (d : Split m) : prior d (-2, -2) = 3*(m+2)-1 := by
  have r : coefficients (-2, -2) = (4, 0, 1, 0, 0, 1, 1, 1, 0, 0, 21, 5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

theorem value7 (d : Split m) : prior d (-1, -2) = 3*(m+2)-4 := by
  have r : coefficients (-1, -2) = (6, 2, 0, 0, 0, 4, 1, 0, 0, 0, 27, 6) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

theorem value8 (d : Split m) : prior d (-1, -3) = 3*(m+2)-4 := by
  have r : coefficients (-1, -3) = (5, 0, 0, 1, 0, 2, 1, 0, 1, 0, 21, 5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

theorem value9 (d : Split m) : prior d (-2, -3) = 4*(m+2)-2 := by
  have r : coefficients (-2, -3) = (4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 27, 6) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

theorem value10 (d : Split m) : prior d (0, -1) = 1*(m+2)-2 := by
  have r : coefficients (0, -1) = (8, 3, 0, 0, 0, 6, 2, 0, 0, 0, 27, 6) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

theorem value11 (d : Split m) : prior d (0, -2) = 2*(m+2)-4 := by
  have r : coefficients (0, -2) = (5, 2, 0, 1, 0, 5, 0, 0, 1, 0, 21, 5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

theorem value12 (d : Split m) : prior d (1, -2) = 2*(m+2)-2 := by
  have r : coefficients (1, -2) = (3, 0, 0, 2, 0, 2, 0, 0, 2, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

theorem value13 (d : Split m) : prior d (1, -3) = 2*(m+2)-1 := by
  have r : coefficients (1, -3) = (1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 12, 3) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

theorem value14 (d : Split m) : prior d (2, -3) = 2*(m+2)-3-d.c := by
  have r : coefficients (2, -3) = (0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 7, 2) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

theorem value15 (d : Split m) : prior d (2, -2) = 2*(m+2)-3-d.c := by
  have r : coefficients (2, -2) = (3, 0, 0, 1, 1, 1, 0, 0, 1, 0, 12, 3) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

theorem value16 (d : Split m) : prior d (1, -1) = 1*(m+2)-2 := by
  have r : coefficients (1, -1) = (6, 1, 0, 1, 0, 5, 2, 0, 1, 0, 21, 5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

theorem value17 (d : Split m) : prior d (2, -1) = 1*(m+2)-2 := by
  have r : coefficients (2, -1) = (5, 1, 0, 2, 0, 3, 0, 0, 2, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

theorem value18 (d : Split m) : prior d (0, -3) = 2*(m+2)-1 := by
  have r : coefficients (0, -3) = (2, 0, 0, 2, 0, 2, 0, 0, 2, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

theorem value19 (d : Split m) : prior d (0, -4) = 2*(m+2) := by
  have r : coefficients (0, -4) = (1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 12, 3) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

theorem value20 (d : Split m) : prior d (-1, -4) = 3*(m+2)-3-d.b := by
  have r : coefficients (-1, -4) = (2, 0, 0, 2, 0, 0, 0, 0, 1, 0, 15, 4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

theorem value21 (d : Split m) : prior d (-2, -4) = 4*(m+2)-3-d.b := by
  have r : coefficients (-2, -4) = (2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 21, 5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

theorem value22 (d : Split m) : prior d (-3, -4) = 5*(m+2)-1 := by
  have r : coefficients (-3, -4) = (1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 27, 6) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have x := d.aa
  have y := d.bb
  have z := d.cc
  omega

#print axioms value22
end TurmiteLean.Highways.SingleRight.Second.Atlas.Peel
