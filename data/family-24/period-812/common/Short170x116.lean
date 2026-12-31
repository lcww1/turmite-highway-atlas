import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort170x116 201 0xa00b00c00d00e00f01001101201300000100200300400500600700800900a00000100200300400500600700800900a00000100200300000100000100000100000100000100200000100000100200300400000100000100200000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 29 "" 16384 8503
#last_grid gridShort170x116 runShort170x116

namespace Short170x116
def rule := Lift.literal 200 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 158, 160, 162, 164, 168, 179, 190]
def split : Second.Split 9 := ⟨5,4,3,1,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,22),.north⟩
def schedule := 0xa00b00c00d00e00f01001101201300000100200300400500600700800900a00000100200300400500600700800900a00000100200300000100000100000100000100000100200000100000100200300400000100000100200000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 158, 160, 162, 164, 168, 179, 190]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=200) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 158, 160, 162, 164, 168, 179, 190]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 8503 (start 29) gridShort170x116 := runShort170x116

theorem grid : Lift.gate 201 13 29 frame split 62909
    (Carrier.stop 201 schedule gridShort170x116) = true := by decide +kernel

theorem entered : Lift.Entry rule 62909 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-21,41,45⟩ 200 29 62909
    (Carrier.stop 201 schedule gridShort170x116) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 62909 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 62909 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 169 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 158, 160, 162, 164, 168]

theorem transferred : RawEntry witness split 62909 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 62909 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 62909 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=62909) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (62909+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=62909) transferred.1.lift transferred.2

theorem length : witness.turns.length = 170 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short170x116
