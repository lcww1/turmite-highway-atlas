import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x770 227 0xf00000000000000100000000100200300000000000100000100000000000000000000000100000000000100200300000000100000000100000100000100000100000000100000000000000000000100200300000000000100200300000000100000100000000100200000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 16 "" 16384 7905
#last_grid gridRef16x770 runRef16x770

namespace Ref16x770
def rule := Lift.literal 226 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 189, 191, 192, 194, 195, 199, 200, 201, 203, 204, 205, 206, 207, 208, 209, 211, 213, 214, 215, 219, 220, 222, 223, 224, 225]
def split : Second.Split 14 := ⟨3,12,5,8,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,2),.east⟩
def schedule := 0xf00000000000000100000000100200300000000000100000100000000000000000000000100000000000100200300000000100000000100000100000100000100000000100000000000000000000100200300000000000100200300000000100000100000000100200000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 227 schedule :=
  Lift.checked (k:=226) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 189, 191, 192, 194, 195, 199, 200, 201, 203, 204, 205, 206, 207, 208, 209, 211, 213, 214, 215, 219, 220, 222, 223, 224, 225]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=226) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 189, 191, 192, 194, 195, 199, 200, 201, 203, 204, 205, 206, 207, 208, 209, 211, 213, 214, 215, 219, 220, 222, 223, 224, 225]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 227 schedule 7905 (start 16) gridRef16x770 := runRef16x770

theorem grid : Lift.gate 227 30 16 frame split 67100
    (Carrier.stop 227 schedule gridRef16x770) = true := by decide +kernel

theorem entered : Lift.Entry rule 67100 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-16,38,45⟩ 226 16 67100
    (Carrier.stop 227 schedule gridRef16x770) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67100 ≤ 226 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67100 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 225 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 189, 191, 192, 194, 195, 199, 200, 201, 203, 204, 205, 206, 207, 208, 209, 211, 213, 214, 215, 219, 220, 222, 223, 224, 225]

theorem transferred : RawEntry witness split 67100 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67100 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67100 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=67100) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67100+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=67100) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 226 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67100 frame ∧
      Highway (fun i => orbit v (67100+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=226) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x770
