import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x495 268 0xc00d00e00f01001101201301401501601700000100200300400500600700800900a00b00000000100000000000100000000100200000000100200000100000000100200000000000100200000100200000000000100000100000000000100200300000100200300400500600000000000000000000000100200300000100200300000000100000100200000000100000100200300000000000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 26 "" 16384 12624
#last_grid gridRef13x495 runRef13x495

namespace Ref13x495
def rule := Lift.literal 267 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 172, 174, 175, 178, 180, 181, 185, 189, 190, 191, 192, 193, 194, 195, 202, 206, 207, 208, 210, 212, 213, 214, 217, 220, 221, 222, 225, 226, 228, 231, 232, 235, 236, 238, 239, 240, 242, 243, 255]
def split : Second.Split 11 := ⟨4,1,3,4,8,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-17),.east⟩
def schedule := 0xc00d00e00f01001101201301401501601700000100200300400500600700800900a00b00000000100000000000100000000100200000000100200000100000000100200000000000100200000100200000000000100000100000000000100200300000100200300400500600000000000000000000000100200300000100200300000000100000100200000000100000100200300000000000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 268 schedule :=
  Lift.checked (k:=267) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 172, 174, 175, 178, 180, 181, 185, 189, 190, 191, 192, 193, 194, 195, 202, 206, 207, 208, 210, 212, 213, 214, 217, 220, 221, 222, 225, 226, 228, 231, 232, 235, 236, 238, 239, 240, 242, 243, 255]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=267) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 172, 174, 175, 178, 180, 181, 185, 189, 190, 191, 192, 193, 194, 195, 202, 206, 207, 208, 210, 212, 213, 214, 217, 220, 221, 222, 225, 226, 228, 231, 232, 235, 236, 238, 239, 240, 242, 243, 255]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 268 schedule 12624 (start 26) gridRef13x495 := runRef13x495

theorem grid : Lift.gate 268 18 26 frame split 109726
    (Carrier.stop 268 schedule gridRef13x495) = true := by decide +kernel

theorem entered : Lift.Entry rule 109726 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-23,45,58⟩ 267 26 109726
    (Carrier.stop 268 schedule gridRef13x495) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 109726 ≤ 267 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 109726 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 243 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 172, 174, 175, 178, 180, 181, 185, 189, 190, 191, 192, 193, 194, 195, 202, 206, 207, 208, 210, 212, 213, 214, 217, 220, 221, 222, 225, 226, 228, 231, 232, 235, 236, 238, 239, 240, 242, 243]

theorem transferred : RawEntry witness split 109726 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 109726 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 109726 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=109726) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (109726+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=109726) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 267 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 109726 frame ∧
      Highway (fun i => orbit v (109726+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=267) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x495
