import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x495 230 0xd00000100200000000000000100200300000000100000000100000100000100000000000000100200000100200000100200300000100000000000000000100200000100000100000000000100000000000000000100200000100000100200300000100000100200000000000000000000100200300000000000000000100200000100000000000000100200000100200000100200000000100200000100200000100000100200300000000000100200300000100200300400500000100000100200300000100200300400500000000100200000000100200300000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 18 "" 16384 7103
#last_grid gridRef14x495 runRef14x495

namespace Ref14x495
def rule := Lift.literal 229 [12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 171, 174, 175, 176, 177, 178, 180, 181, 182, 184, 186, 189, 190, 191, 192, 193, 195, 199, 202, 205, 206, 207, 208, 210, 212, 214, 215, 217, 218, 222, 223, 224, 225, 228]
def split : Second.Split 12 := ⟨3,5,1,6,5,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,-8),.east⟩
def schedule := 0xd00000100200000000000000100200300000000100000000100000100000100000000000000100200000100200000100200300000100000000000000000100200000100000100000000000100000000000000000100200000100000100200300000100000100200000000000000000000100200300000000000000000100200000100000000000000100200000100200000100200000000100200000100200000100000100200300000000000100200300000100200300400500000100000100200300000100200300400500000000100200000000100200300000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 230 schedule :=
  Lift.checked (k:=229) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 171, 174, 175, 176, 177, 178, 180, 181, 182, 184, 186, 189, 190, 191, 192, 193, 195, 199, 202, 205, 206, 207, 208, 210, 212, 214, 215, 217, 218, 222, 223, 224, 225, 228]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=229) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 171, 174, 175, 176, 177, 178, 180, 181, 182, 184, 186, 189, 190, 191, 192, 193, 195, 199, 202, 205, 206, 207, 208, 210, 212, 214, 215, 217, 218, 222, 223, 224, 225, 228]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 230 schedule 7103 (start 18) gridRef14x495 := runRef14x495

theorem grid : Lift.gate 230 19 18 frame split 61744
    (Carrier.stop 230 schedule gridRef14x495) = true := by decide +kernel

theorem entered : Lift.Entry rule 61744 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-15,40,37⟩ 229 18 61744
    (Carrier.stop 230 schedule gridRef14x495) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61744 ≤ 229 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61744 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 228 [12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 171, 174, 175, 176, 177, 178, 180, 181, 182, 184, 186, 189, 190, 191, 192, 193, 195, 199, 202, 205, 206, 207, 208, 210, 212, 214, 215, 217, 218, 222, 223, 224, 225, 228]

theorem transferred : RawEntry witness split 61744 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61744 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61744 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=61744) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61744+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=61744) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 229 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61744 frame ∧
      Highway (fun i => orbit v (61744+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=229) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x495
