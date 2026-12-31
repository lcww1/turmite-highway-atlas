import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort166x013 181 0xa00b00c00d00e00000100200300400500600700800900000000000100000100000000100000100000000100000100200300000100000100000000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 33 "" 16384 8928
#last_grid gridShort166x013 runShort166x013

namespace Short166x013
def rule := Lift.literal 180 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 154, 156, 158, 159, 161, 163, 164, 165, 175]
def split : Second.Split 9 := ⟨6,6,6,0,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(10,23),.north⟩
def schedule := 0xa00b00c00d00e00000100200300400500600700800900000000000100000100000000100000100000000100000100200300000100000100000000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 181 schedule :=
  Lift.checked (k:=180) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 154, 156, 158, 159, 161, 163, 164, 165, 175]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=180) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 154, 156, 158, 159, 161, 163, 164, 165, 175]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 181 schedule 8928 (start 33) gridShort166x013 := runShort166x013

theorem grid : Lift.gate 181 13 33 frame split 62435
    (Carrier.stop 181 schedule gridShort166x013) = true := by decide +kernel

theorem entered : Lift.Entry rule 62435 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-29,-15,43,40⟩ 180 33 62435
    (Carrier.stop 181 schedule gridShort166x013) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 62435 ≤ 180 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 62435 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 154, 156, 158, 159, 161, 163, 164, 165]

theorem transferred : RawEntry witness split 62435 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 62435 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 62435 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=62435) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (62435+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=62435) transferred.1.lift transferred.2

theorem length : witness.turns.length = 166 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short166x013
