import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort166x186 184 0xa00b00c00d00e00f01001100000100200300400500600700800900000000000000100200000000000000100000000100000100200300000100000100000000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 35 "" 16384 7873
#last_grid gridShort166x186 runShort166x186

namespace Short166x186
def rule := Lift.literal 183 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 154, 156, 157, 158, 159, 162, 163, 164, 165, 175]
def split : Second.Split 9 := ⟨4,5,3,2,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,22),.north⟩
def schedule := 0xa00b00c00d00e00f01001100000100200300400500600700800900000000000000100200000000000000100000000100000100200300000100000100000000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 154, 156, 157, 158, 159, 162, 163, 164, 165, 175]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=183) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 154, 156, 157, 158, 159, 162, 163, 164, 165, 175]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 7873 (start 35) gridShort166x186 := runShort166x186

theorem grid : Lift.gate 184 13 35 frame split 55321
    (Carrier.stop 184 schedule gridShort166x186) = true := by decide +kernel

theorem entered : Lift.Entry rule 55321 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-31,-15,44,39⟩ 183 35 55321
    (Carrier.stop 184 schedule gridShort166x186) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55321 ≤ 183 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55321 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 154, 156, 157, 158, 159, 162, 163, 164, 165]

theorem transferred : RawEntry witness split 55321 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55321 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55321 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=55321) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55321+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=55321) transferred.1.lift transferred.2

theorem length : witness.turns.length = 166 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short166x186
