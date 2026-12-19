import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x067 250 0xf00000100200000000100000100000100200000100000100000000100000100200000100200300400500600000100200300400000000000000100200300000000000100200300000100000000000100200300400500600000100000100000000100000100200000100200300000100200300400500600000100000000000000100200300000100000000100000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 30 "" 16384 15944
#last_grid gridRef16x067 runRef16x067

namespace Ref16x067
def rule := Lift.literal 249 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 158, 159, 161, 165, 166, 167, 168, 170, 177, 181, 184, 186, 187, 189, 191, 198, 199, 200, 202, 206, 207, 208, 212, 213, 214, 215, 220, 227, 230, 232, 233, 235, 237, 240, 242, 244, 245, 248]
def split : Second.Split 14 := ⟨11,8,7,0,4,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,3),.east⟩
def schedule := 0xf00000100200000000100000100000100200000100000100000000100000100200000100200300400500600000100200300400000000000000100200300000000000100200300000100000000000100200300400500600000100000100000000100000100200000100200300000100200300400500600000100000000000000100200300000100000000100000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 250 schedule :=
  Lift.checked (k:=249) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 158, 159, 161, 165, 166, 167, 168, 170, 177, 181, 184, 186, 187, 189, 191, 198, 199, 200, 202, 206, 207, 208, 212, 213, 214, 215, 220, 227, 230, 232, 233, 235, 237, 240, 242, 244, 245, 248]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=249) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 158, 159, 161, 165, 166, 167, 168, 170, 177, 181, 184, 186, 187, 189, 191, 198, 199, 200, 202, 206, 207, 208, 212, 213, 214, 215, 220, 227, 230, 232, 233, 235, 237, 240, 242, 244, 245, 248]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 250 schedule 15944 (start 30) gridRef16x067 := runRef16x067

theorem grid : Lift.gate 250 44 30 frame split 122818
    (Carrier.stop 250 schedule gridRef16x067) = true := by decide +kernel

theorem entered : Lift.Entry rule 122818 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-29,47,56⟩ 249 30 122818
    (Carrier.stop 250 schedule gridRef16x067) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 122818 ≤ 249 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 122818 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 248 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 158, 159, 161, 165, 166, 167, 168, 170, 177, 181, 184, 186, 187, 189, 191, 198, 199, 200, 202, 206, 207, 208, 212, 213, 214, 215, 220, 227, 230, 232, 233, 235, 237, 240, 242, 244, 245, 248]

theorem transferred : RawEntry witness split 122818 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 122818 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 122818 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=122818) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (122818+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=122818) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 249 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 122818 frame ∧
      Highway (fun i => orbit v (122818+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=249) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x067
