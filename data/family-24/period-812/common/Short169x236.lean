import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort169x236 180 0xa00000100200300400500600700800900a00b00c00d00000100000000000000100200300400000000100000000000100000100200000100000100200300400500600000100000000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 8734
#last_grid gridShort169x236 runShort169x236

namespace Short169x236
def rule := Lift.literal 179 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 142, 144, 147, 149, 150, 151, 153, 154, 159, 160, 161, 162, 164, 178]
def split : Second.Split 9 := ⟨4,0,3,2,7,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,9),.north⟩
def schedule := 0xa00000100200300400500600700800900a00b00c00d00000100000000000000100200300400000000100000000000100000100200000100000100200300400500600000100000000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 142, 144, 147, 149, 150, 151, 153, 154, 159, 160, 161, 162, 164, 178]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=179) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 142, 144, 147, 149, 150, 151, 153, 154, 159, 160, 161, 162, 164, 178]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 8734 (start 21) gridShort169x236 := runShort169x236

theorem grid : Lift.gate 180 22 21 frame split 60859
    (Carrier.stop 180 schedule gridShort169x236) = true := by decide +kernel

theorem entered : Lift.Entry rule 60859 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-19,47,39⟩ 179 21 60859
    (Carrier.stop 180 schedule gridShort169x236) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60859 ≤ 179 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60859 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 142, 144, 147, 149, 150, 151, 153, 154, 159, 160, 161, 162, 164]

theorem transferred : RawEntry witness split 60859 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60859 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60859 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=60859) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60859+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=60859) transferred.1.lift transferred.2

theorem length : witness.turns.length = 169 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short169x236
