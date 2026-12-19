import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x204 211 0xf01000000000100200000000100200000000100200300000100200300400000100200300400500600700800900a00000100000000100200000100200300000000000100000100200000000000000100200000000100000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 22 "" 16384 9140
#last_grid gridRef16x204 runRef16x204

namespace Ref16x204
def rule := Lift.literal 210 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 179, 190, 195, 199, 200, 203, 204, 207, 208]
def split : Second.Split 14 := ⟨1,0,9,10,12,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,3),.east⟩
def schedule := 0xf01000000000100200000000100200000000100200300000100200300400000100200300400500600700800900a00000100000000100200000100200300000000000100000100200000000000000100200000000100000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 211 schedule :=
  Lift.checked (k:=210) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 179, 190, 195, 199, 200, 203, 204, 207, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=210) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 179, 190, 195, 199, 200, 203, 204, 207, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 211 schedule 9140 (start 22) gridRef16x204 := runRef16x204

theorem grid : Lift.gate 211 38 22 frame split 83574
    (Carrier.stop 211 schedule gridRef16x204) = true := by decide +kernel

theorem entered : Lift.Entry rule 83574 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-23,39,52⟩ 210 22 83574
    (Carrier.stop 211 schedule gridRef16x204) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 83574 ≤ 210 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 83574 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 208 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 179, 190, 195, 199, 200, 203, 204, 207, 208]

theorem transferred : RawEntry witness split 83574 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 83574 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 83574 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=83574) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (83574+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=83574) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 210 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 83574 frame ∧
      Highway (fun i => orbit v (83574+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=210) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x204
