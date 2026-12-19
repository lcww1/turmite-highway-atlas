import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x564 236 0xf01001101200000100200000000000000000100200000000100000000100200300000000100200000000000100200000000100000100200000100200000100200000100000100000000000100000100200000100200300000100200300400500600000100000000000000100200300000100000000100000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 21 "" 16384 11730
#last_grid gridRef16x564 runRef16x564

namespace Ref16x564
def rule := Lift.literal 235 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 158, 159, 161, 165, 166, 167, 168, 170, 177, 181, 184, 186, 187, 188, 190, 192, 195, 198, 201, 203, 204, 207, 208, 209, 212, 213, 217, 218, 220, 221, 224, 225, 226, 227, 228, 231]
def split : Second.Split 14 := ⟨2,11,9,9,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,3),.east⟩
def schedule := 0xf01001101200000100200000000000000000100200000000100000000100200300000000100200000000000100200000000100000100200000100200000100200000100000100000000000100000100200000100200300000100200300400500600000100000000000000100200300000100000000100000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 236 schedule :=
  Lift.checked (k:=235) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 158, 159, 161, 165, 166, 167, 168, 170, 177, 181, 184, 186, 187, 188, 190, 192, 195, 198, 201, 203, 204, 207, 208, 209, 212, 213, 217, 218, 220, 221, 224, 225, 226, 227, 228, 231]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=235) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 158, 159, 161, 165, 166, 167, 168, 170, 177, 181, 184, 186, 187, 188, 190, 192, 195, 198, 201, 203, 204, 207, 208, 209, 212, 213, 217, 218, 220, 221, 224, 225, 226, 227, 228, 231]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 236 schedule 11730 (start 21) gridRef16x564 := runRef16x564

theorem grid : Lift.gate 236 34 21 frame split 91338
    (Carrier.stop 236 schedule gridRef16x564) = true := by decide +kernel

theorem entered : Lift.Entry rule 91338 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-19,38,46⟩ 235 21 91338
    (Carrier.stop 236 schedule gridRef16x564) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 91338 ≤ 235 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 91338 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 231 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 158, 159, 161, 165, 166, 167, 168, 170, 177, 181, 184, 186, 187, 188, 190, 192, 195, 198, 201, 203, 204, 207, 208, 209, 212, 213, 217, 218, 220, 221, 224, 225, 226, 227, 228, 231]

theorem transferred : RawEntry witness split 91338 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 91338 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 91338 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=91338) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (91338+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=91338) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 235 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 91338 frame ∧
      Highway (fun i => orbit v (91338+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=235) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x564
