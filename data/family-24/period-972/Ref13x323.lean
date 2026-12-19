import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x323 115 0xc00d00e00f01001101201301401501601701801900000000100000000100200000000000000100200300400500000000100200300400000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1337
#last_grid gridRef13x323 runRef13x323

namespace Ref13x323
def rule := Lift.literal 114 [11, 24, 37, 50, 63, 75, 76, 78, 83, 84, 90, 91, 92, 93, 96, 97, 99, 100]
def split : Second.Split 11 := ⟨2,6,11,6,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00e00f01001101201301401501601701801900000000100000000100200000000000000100200300400500000000100200300400000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 115 schedule :=
  Lift.checked (k:=114) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 83, 84, 90, 91, 92, 93, 96, 97, 99, 100]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=114) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 83, 84, 90, 91, 92, 93, 96, 97, 99, 100]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 115 schedule 1337 (start 11) gridRef13x323 := runRef13x323

theorem grid : Lift.gate 115 13 11 frame split 16523
    (Carrier.stop 115 schedule gridRef13x323) = true := by decide +kernel

theorem entered : Lift.Entry rule 16523 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,23,28⟩ 114 11 16523
    (Carrier.stop 115 schedule gridRef13x323) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16523 ≤ 114 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 16523 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 102 [11, 24, 37, 50, 63, 75, 76, 78, 83, 84, 90, 91, 92, 93, 96, 97, 99, 100]

theorem transferred : RawEntry witness split 16523 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 16523 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 16523 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=16523) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (16523+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=16523) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 114 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16523 frame ∧
      Highway (fun i => orbit v (16523+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=114) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x323
