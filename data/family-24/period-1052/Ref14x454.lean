import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x454 170 0xd00000000000000000100200000100000000100000000000000000000100000100000000100200300000100000100000100200300400000100200300400500600000100000100000100000100200000100200300400500000000000100200300400500000100200300000100200300000000100000000100000000100000000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 16 "" 16384 2728
#last_grid gridRef14x454 runRef14x454

namespace Ref14x454
def rule := Lift.literal 169 [12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 88, 89, 91, 92, 94, 95, 99, 103, 109, 110, 111, 117, 120, 122, 124, 126, 133, 138, 140, 142, 146, 147, 149, 151, 152, 153, 154, 155, 156, 158, 159, 161, 164, 165, 166, 167, 168]
def split : Second.Split 12 := ⟨6,9,0,3,1,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xd00000000000000000100200000100000000100000000000000000000100000100000000100200300000100000100000100200300400000100200300400500600000100000100000100000100200000100200300400500000000000100200300400500000100200300000100200300000000100000000100000000100000000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 170 schedule :=
  Lift.checked (k:=169) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 88, 89, 91, 92, 94, 95, 99, 103, 109, 110, 111, 117, 120, 122, 124, 126, 133, 138, 140, 142, 146, 147, 149, 151, 152, 153, 154, 155, 156, 158, 159, 161, 164, 165, 166, 167, 168]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=169) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 88, 89, 91, 92, 94, 95, 99, 103, 109, 110, 111, 117, 120, 122, 124, 126, 133, 138, 140, 142, 146, 147, 149, 151, 152, 153, 154, 155, 156, 158, 159, 161, 164, 165, 166, 167, 168]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 170 schedule 2728 (start 16) gridRef14x454 := runRef14x454

theorem grid : Lift.gate 170 20 16 frame split 31426
    (Carrier.stop 170 schedule gridRef14x454) = true := by decide +kernel

theorem entered : Lift.Entry rule 31426 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-15,33,29⟩ 169 16 31426
    (Carrier.stop 170 schedule gridRef14x454) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31426 ≤ 169 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31426 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 88, 89, 91, 92, 94, 95, 99, 103, 109, 110, 111, 117, 120, 122, 124, 126, 133, 138, 140, 142, 146, 147, 149, 151, 152, 153, 154, 155, 156, 158, 159, 161, 164, 165, 166, 167, 168]

theorem transferred : RawEntry witness split 31426 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31426 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31426 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=31426) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31426+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=31426) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 169 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31426 frame ∧
      Highway (fun i => orbit v (31426+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=169) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x454
