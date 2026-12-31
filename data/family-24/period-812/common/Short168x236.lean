import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort168x236 193 0xa00b00c00d00000100200300400500600700800900a00000100200300400500600700800900000000100000100000100200300400500600700800000100000000000100000100200000100000100200300400500600000100000000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 9144
#last_grid gridShort168x236 runShort168x236

namespace Short168x236
def rule := Lift.literal 192 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 142, 144, 147, 149, 150, 151, 153, 162, 164, 166, 167, 177, 188]
def split : Second.Split 9 := ⟨4,0,3,2,7,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,9),.north⟩
def schedule := 0xa00b00c00d00000100200300400500600700800900a00000100200300400500600700800900000000100000100000100200300400500600700800000100000000000100000100200000100000100200300400500600000100000000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 193 schedule :=
  Lift.checked (k:=192) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 142, 144, 147, 149, 150, 151, 153, 162, 164, 166, 167, 177, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=192) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 142, 144, 147, 149, 150, 151, 153, 162, 164, 166, 167, 177, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 193 schedule 9144 (start 21) gridShort168x236 := runShort168x236

theorem grid : Lift.gate 193 25 21 frame split 64183
    (Carrier.stop 193 schedule gridShort168x236) = true := by decide +kernel

theorem entered : Lift.Entry rule 64183 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-19,47,42⟩ 192 21 64183
    (Carrier.stop 193 schedule gridShort168x236) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 64183 ≤ 192 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 64183 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 167 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 142, 144, 147, 149, 150, 151, 153, 162, 164, 166, 167]

theorem transferred : RawEntry witness split 64183 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 64183 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 64183 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=64183) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (64183+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=64183) transferred.1.lift transferred.2

theorem length : witness.turns.length = 168 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short168x236
