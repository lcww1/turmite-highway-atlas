import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort166x236 184 0xa00b00c00d00e00f01001100000100200300400500600700800900000000000100000100200300400500600700000100000000000100000100200000100000100200300400500600000100000000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 26 "" 16384 10052
#last_grid gridShort166x236 runShort166x236

namespace Short166x236
def rule := Lift.literal 183 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 142, 144, 147, 149, 150, 151, 153, 161, 163, 164, 165, 175]
def split : Second.Split 9 := ⟨4,0,3,2,7,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,9),.north⟩
def schedule := 0xa00b00c00d00e00f01001100000100200300400500600700800900000000000100000100200300400500600700000100000000000100000100200000100000100200300400500600000100000000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 142, 144, 147, 149, 150, 151, 153, 161, 163, 164, 165, 175]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=183) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 142, 144, 147, 149, 150, 151, 153, 161, 163, 164, 165, 175]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 10052 (start 26) gridShort166x236 := runShort166x236

theorem grid : Lift.gate 184 25 26 frame split 70715
    (Carrier.stop 184 schedule gridShort166x236) = true := by decide +kernel

theorem entered : Lift.Entry rule 70715 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-20,52,43⟩ 183 26 70715
    (Carrier.stop 184 schedule gridShort166x236) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 70715 ≤ 183 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 70715 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 142, 144, 147, 149, 150, 151, 153, 161, 163, 164, 165]

theorem transferred : RawEntry witness split 70715 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 70715 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 70715 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=70715) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (70715+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=70715) transferred.1.lift transferred.2

theorem length : witness.turns.length = 166 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short166x236
