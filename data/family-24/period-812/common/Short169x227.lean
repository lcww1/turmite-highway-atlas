import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort169x227 202 0xa00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100000100200000100000000000000000100000100000100200000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000100000000000000000100200000000100000100200000100200300400000100200300400000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 24 "" 16384 7021
#last_grid gridShort169x227 runShort169x227

namespace Short169x227
def rule := Lift.literal 201 [9, 20, 31, 42, 53, 63, 68, 73, 76, 78, 79, 82, 83, 84, 85, 86, 88, 89, 91, 92, 103, 114, 125, 136, 147, 150, 152, 154, 155, 156, 157, 158, 160, 163, 165, 178, 189, 200]
def split : Second.Split 9 := ⟨4,1,2,2,6,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xa00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100000100200000100000000000000000100000100000100200000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000100000000000000000100200000000100000100200000100200300400000100200300400000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 202 schedule :=
  Lift.checked (k:=201) (rs:=[9, 20, 31, 42, 53, 63, 68, 73, 76, 78, 79, 82, 83, 84, 85, 86, 88, 89, 91, 92, 103, 114, 125, 136, 147, 150, 152, 154, 155, 156, 157, 158, 160, 163, 165, 178, 189, 200]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=201) (rs:=[9, 20, 31, 42, 53, 63, 68, 73, 76, 78, 79, 82, 83, 84, 85, 86, 88, 89, 91, 92, 103, 114, 125, 136, 147, 150, 152, 154, 155, 156, 157, 158, 160, 163, 165, 178, 189, 200]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 202 schedule 7021 (start 24) gridShort169x227 := runShort169x227

theorem grid : Lift.gate 202 15 24 frame split 56319
    (Carrier.stop 202 schedule gridShort169x227) = true := by decide +kernel

theorem entered : Lift.Entry rule 56319 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-16,38,44⟩ 201 24 56319
    (Carrier.stop 202 schedule gridShort169x227) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56319 ≤ 201 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 56319 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [9, 20, 31, 42, 53, 63, 68, 73, 76, 78, 79, 82, 83, 84, 85, 86, 88, 89, 91, 92, 103, 114, 125, 136, 147, 150, 152, 154, 155, 156, 157, 158, 160, 163, 165]

theorem transferred : RawEntry witness split 56319 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 56319 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 56319 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=56319) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (56319+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=56319) transferred.1.lift transferred.2

theorem length : witness.turns.length = 169 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short169x227
