import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder013 172 0xa00000100200000000000000000100000100000000100000100000000100000100200300000100000100000000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 33 "" 16384 8670
#last_grid gridOrder013 runOrder013

namespace Order013
def rule := Lift.literal 171 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 154, 156, 158, 159, 161, 163, 164, 165, 166, 167, 170]
def split : Second.Split 9 := ⟨6,6,6,0,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(10,23),.north⟩
def schedule := 0xa00000100200000000000000000100000100000000100000100000000100000100200300000100000100000000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 172 schedule :=
  Lift.checked (k:=171) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 154, 156, 158, 159, 161, 163, 164, 165, 166, 167, 170]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=171) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 154, 156, 158, 159, 161, 163, 164, 165, 166, 167, 170]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 172 schedule 8670 (start 33) gridOrder013 := runOrder013

theorem grid : Lift.gate 172 13 33 frame split 61379
    (Carrier.stop 172 schedule gridOrder013) = true := by decide +kernel

theorem entered : Lift.Entry rule 61379 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-29,-15,43,40⟩ 171 33 61379
    (Carrier.stop 172 schedule gridOrder013) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61379 ≤ 171 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61379 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 170 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 154, 156, 158, 159, 161, 163, 164, 165, 166, 167, 170]

theorem transferred : RawEntry witness split 61379 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61379 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61379 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=61379) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61379+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=61379) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 171 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61379 frame ∧
      Highway (fun i => orbit v (61379+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=171) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order013
