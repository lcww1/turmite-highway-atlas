import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1040 232 0xf00000000100000100000000100200000000100000000000000100200300400000000000000000100000100000000100200300000100000000100000000100000100000100000100000000100000000000000000000100200300000000000100200300000000100000100000000100200000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 18 "" 16384 12999
#last_grid gridRef16x1040 runRef16x1040

namespace Ref16x1040
def rule := Lift.literal 231 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 189, 191, 192, 194, 195, 197, 201, 202, 204, 206, 207, 208, 209, 210, 215, 216, 217, 218, 220, 221, 224, 225, 227, 229, 230]
def split : Second.Split 14 := ⟨5,4,5,6,8,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,0),.east⟩
def schedule := 0xf00000000100000100000000100200000000100000000000000100200300400000000000000000100000100000000100200300000100000000100000000100000100000100000100000000100000000000000000000100200300000000000100200300000000100000100000000100200000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 189, 191, 192, 194, 195, 197, 201, 202, 204, 206, 207, 208, 209, 210, 215, 216, 217, 218, 220, 221, 224, 225, 227, 229, 230]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=231) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 189, 191, 192, 194, 195, 197, 201, 202, 204, 206, 207, 208, 209, 210, 215, 216, 217, 218, 220, 221, 224, 225, 227, 229, 230]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 12999 (start 18) gridRef16x1040 := runRef16x1040

theorem grid : Lift.gate 232 32 18 frame split 102100
    (Carrier.stop 232 schedule gridRef16x1040) = true := by decide +kernel

theorem entered : Lift.Entry rule 102100 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-20,46,51⟩ 231 18 102100
    (Carrier.stop 232 schedule gridRef16x1040) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 102100 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 102100 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 230 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 189, 191, 192, 194, 195, 197, 201, 202, 204, 206, 207, 208, 209, 210, 215, 216, 217, 218, 220, 221, 224, 225, 227, 229, 230]

theorem transferred : RawEntry witness split 102100 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 102100 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 102100 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=102100) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (102100+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=102100) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 102100 frame ∧
      Highway (fun i => orbit v (102100+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1040
