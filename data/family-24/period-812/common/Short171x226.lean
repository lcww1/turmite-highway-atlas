import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort171x226 200 0xa00b00c00d00e00f01001100000100200300400500600700800900a00000100200300400500600700800900a00000000100200000100200300000100200000100000100000000100000100200300000100000100000000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 32 "" 16384 12146
#last_grid gridShort171x226 runShort171x226

namespace Short171x226
def rule := Lift.literal 199 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 154, 156, 158, 161, 165, 168, 169, 180, 191]
def split : Second.Split 9 := ⟨2,6,6,4,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(10,23),.north⟩
def schedule := 0xa00b00c00d00e00f01001100000100200300400500600700800900a00000100200300400500600700800900a00000000100200000100200300000100200000100000100000000100000100200300000100000100000000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 200 schedule :=
  Lift.checked (k:=199) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 154, 156, 158, 161, 165, 168, 169, 180, 191]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=199) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 154, 156, 158, 161, 165, 168, 169, 180, 191]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 200 schedule 12146 (start 32) gridShort171x226 := runShort171x226

theorem grid : Lift.gate 200 15 32 frame split 87483
    (Carrier.stop 200 schedule gridShort171x226) = true := by decide +kernel

theorem entered : Lift.Entry rule 87483 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-28,-18,61,45⟩ 199 32 87483
    (Carrier.stop 200 schedule gridShort171x226) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 87483 ≤ 199 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 87483 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 170 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 154, 156, 158, 161, 165, 168, 169]

theorem transferred : RawEntry witness split 87483 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 87483 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 87483 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=87483) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (87483+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=87483) transferred.1.lift transferred.2

theorem length : witness.turns.length = 171 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short171x226
