import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x462 180 0xd00000100200000000100000100000100200300400500000000100200000100200000000100000100200300400500000000100000000100000100200000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 2783
#last_grid gridRef14x462 runRef14x462

namespace Ref14x462
def rule := Lift.literal 179 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 142, 144, 145, 147, 148, 154, 156, 157, 160, 163, 164, 170, 172, 174, 175, 178]
def split : Second.Split 12 := ⟨3,2,7,6,8,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00000100200000000100000100000100200300400500000000100200000100200000000100000100200300400500000000100000000100000100200000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 142, 144, 145, 147, 148, 154, 156, 157, 160, 163, 164, 170, 172, 174, 175, 178]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=179) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 142, 144, 145, 147, 148, 154, 156, 157, 160, 163, 164, 170, 172, 174, 175, 178]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 2783 (start 11) gridRef14x462 := runRef14x462

theorem grid : Lift.gate 180 13 11 frame split 21831
    (Carrier.stop 180 schedule gridRef14x462) = true := by decide +kernel

theorem entered : Lift.Entry rule 21831 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,23,24⟩ 179 11 21831
    (Carrier.stop 180 schedule gridRef14x462) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21831 ≤ 179 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21831 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 178 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 142, 144, 145, 147, 148, 154, 156, 157, 160, 163, 164, 170, 172, 174, 175, 178]

theorem transferred : RawEntry witness split 21831 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21831 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21831 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=21831) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21831+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=21831) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 179 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21831 frame ∧
      Highway (fun i => orbit v (21831+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=179) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x462
