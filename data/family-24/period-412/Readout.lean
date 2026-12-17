import TurmiteLean.Reachability

/-! Three unwrapped departure counts determine the phase of every
29-right split. They only filter proposals. All other cells still matter. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Readout
open Multiplicity Lift Reachability

variable {m : Nat}

def weight (q : Cell) (p : Pose) : List Gap → Row
  | [] => ⟨0,0,0,0,0⟩
  | g::gs =>
    let u := hop p true
    let t := List.replicate g.2 false
    bump (weight q (finish u t) gs) g.1 (credit q p.1 + cost q u t) (cost q u lap)

theorem eval (d : Split m) (q : Cell) (p : Pose) (gs : List Gap) :
    (weight q p gs).value d = tally d q p gs := by
  induction gs generalizing p with
  | nil => simp [weight,tally,Row.value]
  | cons g gs ih =>
    simp only [weight,bump_value,ih,tally]
    omega

def coefficients (z : Cell) :=
  let q := weight z initial plan
  let r := weight z middle plan
  (q.base,q.span,q.a,q.b,q.c,r.base,r.span,r.a,r.b,r.c,profile (z.2-z.1))

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem priorA (d : Split m) : prior d (-4,-3) = 4*(m+2)-6-d.a := by
  have r : coefficients (-4,-3) = (1,0,1,0,0,0,0,0,0,0,15,4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have := d.aa
  omega

theorem priorB (d : Split m) : prior d (-2,-5) = 4*(m+2)-5-d.b := by
  have r : coefficients (-2,-5) = (0,0,0,1,0,0,0,0,0,0,15,4) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have := d.aa
  omega

theorem priorC (d : Split m) : prior d (3,-3) = m-d.c := by
  have r : coefficients (3,-3) = (0,0,0,0,1,0,0,0,0,0,3,1) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have := d.aa
  omega

theorem priorhead (d : Split m) : prior d (0,0) = m := by
  have r : coefficients (0,0) = (7,1,1,0,0,5,2,1,0,0,21,5) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have := d.aa
  omega

theorem priorrear (d : Split m) : prior d (-3,-4) = 5*(m+2)-1 := by
  have r : coefficients (-3,-4) = (1,1,0,0,0,0,0,0,0,0,27,6) := by simp only [coefficients,Prod.mk.injEq];decide +kernel
  simp only [coefficients, Prod.mk.injEq] at r
  obtain ⟨a,b,c,e,f,g,h,i,j,k,u⟩ := r
  rw [lift_eq]
  simp only [lift,← eval,Row.value,expected,u,a,b,c,e,f,g,h,i,j,k,Split.flip]
  have := d.aa
  omega

theorem decode {w : Word} {T : Nat} {F : Frame} {d : Split m}
    (e : RawEntry w d T F) :
    let n := m+2
    let g := fun p => FreeTurn.count w (F.place p) T
    g (0,0) = n-2 ∧ g (-3,-4) = 5*n-1 ∧
    g (-4,-3) + d.a = 4*n-6 ∧ g (-2,-5) + d.b = 4*n-5 ∧ g (3,-3) + d.c = n-2 := by
  dsimp only
  rw [e.visits _ (by decide),e.visits _ (by decide),e.visits _ (by decide),
      e.visits _ (by decide),e.visits _ (by decide),priorhead,priorrear,priorA,priorB,priorC]
  have := d.aa
  have := d.bb
  have := d.cc
  omega

#print axioms decode
end TurmiteLean.Highways.SingleRight.Second.Atlas.Readout
