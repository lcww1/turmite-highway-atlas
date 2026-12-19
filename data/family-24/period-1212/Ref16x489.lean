import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x489 238 0xf01000000000000000000000100000000100200300000000000100200000100200300000000000100200300000100200300400000000000000000000100200000000000100200000100000000100000100000000100000000000000000000100200300000000000100200300000000100000100000000100200000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 28 "" 16384 17643
#last_grid gridRef16x489 runRef16x489

namespace Ref16x489
def rule := Lift.literal 237 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 188, 190, 193, 194, 195, 198, 199, 200, 201, 202, 203, 208, 212, 213, 214, 218, 221, 222, 223, 227, 228, 230, 231, 232, 233, 234, 235]
def split : Second.Split 14 := ⟨9,6,5,2,6,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,2),.east⟩
def schedule := 0xf01000000000000000000000100000000100200300000000000100200000100200300000000000100200300000100200300400000000000000000000100200000000000100200000100000000100000100000000100000000000000000000100200300000000000100200300000000100000100000000100200000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 188, 190, 193, 194, 195, 198, 199, 200, 201, 202, 203, 208, 212, 213, 214, 218, 221, 222, 223, 227, 228, 230, 231, 232, 233, 234, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=237) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 188, 190, 193, 194, 195, 198, 199, 200, 201, 202, 203, 208, 212, 213, 214, 218, 221, 222, 223, 227, 228, 230, 231, 232, 233, 234, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 17643 (start 28) gridRef16x489 := runRef16x489

theorem grid : Lift.gate 238 40 28 frame split 119136
    (Carrier.stop 238 schedule gridRef16x489) = true := by decide +kernel

theorem entered : Lift.Entry rule 119136 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-26,46,55⟩ 237 28 119136
    (Carrier.stop 238 schedule gridRef16x489) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 119136 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 119136 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 188, 190, 193, 194, 195, 198, 199, 200, 201, 202, 203, 208, 212, 213, 214, 218, 221, 222, 223, 227, 228, 230, 231, 232, 233, 234, 235]

theorem transferred : RawEntry witness split 119136 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 119136 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 119136 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=119136) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (119136+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=119136) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 119136 frame ∧
      Highway (fun i => orbit v (119136+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x489
