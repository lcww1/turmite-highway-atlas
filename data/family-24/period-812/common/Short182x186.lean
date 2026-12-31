import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort182x186 219 0xa00b00c00d00e00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200000000000000100200300400500000100200000000100000000100200300000100200300000000000100200300000100000100000000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 35 "" 16384 12047
#last_grid gridShort182x186 runShort182x186

namespace Short182x186
def rule := Lift.literal 218 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 152, 153, 157, 161, 162, 164, 165, 168, 174, 175, 176, 177, 180, 191, 202, 213]
def split : Second.Split 9 := ⟨4,5,3,2,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,22),.north⟩
def schedule := 0xa00b00c00d00e00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200000000000000100200300400500000100200000000100000000100200300000100200300000000000100200300000100000100000000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 219 schedule :=
  Lift.checked (k:=218) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 152, 153, 157, 161, 162, 164, 165, 168, 174, 175, 176, 177, 180, 191, 202, 213]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=218) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 152, 153, 157, 161, 162, 164, 165, 168, 174, 175, 176, 177, 180, 191, 202, 213]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 219 schedule 12047 (start 35) gridShort182x186 := runShort182x186

theorem grid : Lift.gate 219 14 35 frame split 80301
    (Carrier.stop 219 schedule gridShort182x186) = true := by decide +kernel

theorem entered : Lift.Entry rule 80301 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-31,-21,46,46⟩ 218 35 80301
    (Carrier.stop 219 schedule gridShort182x186) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 80301 ≤ 218 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 80301 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 181 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 152, 153, 157, 161, 162, 164, 165, 168, 174, 175, 176, 177, 180]

theorem transferred : RawEntry witness split 80301 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 80301 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 80301 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=80301) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (80301+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=80301) transferred.1.lift transferred.2

theorem length : witness.turns.length = 182 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short182x186
