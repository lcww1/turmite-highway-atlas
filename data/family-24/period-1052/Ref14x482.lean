import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x482 175 0xd00000100200300000000100000100000000000000100000000000100200300400000000100000000000100000000100200000100000100200000100200000000000000100000100000100200300400000000100000100000000100000000000000000000100000000000100200300400000000100000100000100200300000000000100200000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 24 "" 16384 10602
#last_grid gridRef14x482 runRef14x482

namespace Ref14x482
def rule := Lift.literal 174 [12, 26, 40, 54, 68, 82, 85, 88, 89, 90, 94, 96, 98, 99, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 118, 120, 121, 126, 128, 130, 131, 132, 133, 136, 139, 141, 144, 145, 147, 148, 149, 151, 152, 157, 158, 159, 161, 162, 163, 164, 166, 168, 169, 173]
def split : Second.Split 12 := ⟨6,6,11,3,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,5),.east⟩
def schedule := 0xd00000100200300000000100000100000000000000100000000000100200300400000000100000000000100000000100200000100000100200000100200000000000000100000100000100200300400000000100000100000000100000000000000000000100000000000100200300400000000100000100000100200300000000000100200000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 175 schedule :=
  Lift.checked (k:=174) (rs:=[12, 26, 40, 54, 68, 82, 85, 88, 89, 90, 94, 96, 98, 99, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 118, 120, 121, 126, 128, 130, 131, 132, 133, 136, 139, 141, 144, 145, 147, 148, 149, 151, 152, 157, 158, 159, 161, 162, 163, 164, 166, 168, 169, 173]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=174) (rs:=[12, 26, 40, 54, 68, 82, 85, 88, 89, 90, 94, 96, 98, 99, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 118, 120, 121, 126, 128, 130, 131, 132, 133, 136, 139, 141, 144, 145, 147, 148, 149, 151, 152, 157, 158, 159, 161, 162, 163, 164, 166, 168, 169, 173]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 175 schedule 10602 (start 24) gridRef14x482 := runRef14x482

theorem grid : Lift.gate 175 44 24 frame split 100546
    (Carrier.stop 175 schedule gridRef14x482) = true := by decide +kernel

theorem entered : Lift.Entry rule 100546 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-27,44,63⟩ 174 24 100546
    (Carrier.stop 175 schedule gridRef14x482) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 100546 ≤ 174 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 100546 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 173 [12, 26, 40, 54, 68, 82, 85, 88, 89, 90, 94, 96, 98, 99, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 118, 120, 121, 126, 128, 130, 131, 132, 133, 136, 139, 141, 144, 145, 147, 148, 149, 151, 152, 157, 158, 159, 161, 162, 163, 164, 166, 168, 169, 173]

theorem transferred : RawEntry witness split 100546 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 100546 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 100546 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=100546) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (100546+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=100546) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 174 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 100546 frame ∧
      Highway (fun i => orbit v (100546+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=174) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x482
