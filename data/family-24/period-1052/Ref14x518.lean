import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x518 226 0xd00000100000000100200300000100200000000000100200300000100000100000000000100200000100200300000000100200000000100200300000000100000100200000100200000000000000100200000100000100200300000100000100200000000000000000000100200300000000000000000100200000100000000000000100200000100200000100200000000100200000100200000100000100200300000000000100200300000100200300400500000100000100200300000100200300400500000000100200000000100200300000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 26 "" 16384 9299
#last_grid gridRef14x518 runRef14x518

namespace Ref14x518
def rule := Lift.literal 225 [12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 171, 174, 175, 176, 177, 180, 183, 185, 186, 190, 191, 194, 195, 199, 202, 203, 204, 206, 208, 212, 213, 214, 217, 221, 222, 224]
def split : Second.Split 12 := ⟨6,4,1,3,6,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-6),.east⟩
def schedule := 0xd00000100000000100200300000100200000000000100200300000100000100000000000100200000100200300000000100200000000100200300000000100000100200000100200000000000000100200000100000100200300000100000100200000000000000000000100200300000000000000000100200000100000000000000100200000100200000100200000000100200000100200000100000100200300000000000100200300000100200300400500000100000100200300000100200300400500000000100200000000100200300000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 226 schedule :=
  Lift.checked (k:=225) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 171, 174, 175, 176, 177, 180, 183, 185, 186, 190, 191, 194, 195, 199, 202, 203, 204, 206, 208, 212, 213, 214, 217, 221, 222, 224]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=225) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 171, 174, 175, 176, 177, 180, 183, 185, 186, 190, 191, 194, 195, 199, 202, 203, 204, 206, 208, 212, 213, 214, 217, 221, 222, 224]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 226 schedule 9299 (start 26) gridRef14x518 := runRef14x518

theorem grid : Lift.gate 226 30 26 frame split 83196
    (Carrier.stop 226 schedule gridRef14x518) = true := by decide +kernel

theorem entered : Lift.Entry rule 83196 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-24,46,49⟩ 225 26 83196
    (Carrier.stop 226 schedule gridRef14x518) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 83196 ≤ 225 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 83196 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 224 [12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 171, 174, 175, 176, 177, 180, 183, 185, 186, 190, 191, 194, 195, 199, 202, 203, 204, 206, 208, 212, 213, 214, 217, 221, 222, 224]

theorem transferred : RawEntry witness split 83196 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 83196 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 83196 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=83196) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (83196+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=83196) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 225 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 83196 frame ∧
      Highway (fun i => orbit v (83196+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=225) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x518
