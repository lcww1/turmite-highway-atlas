import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x579 248 0xf00000100000100200000100200000000100200000000100200000000100200000100000100200000000100000000100200300000000100200000000000100200000000100000100200000100200000100200000100000100000000000100000100200000100200300000100200300400500600000100000000000000100200300000100000000100000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 21 "" 16384 12446
#last_grid gridRef16x579 runRef16x579

namespace Ref16x579
def rule := Lift.literal 247 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 158, 159, 161, 165, 166, 167, 168, 170, 177, 181, 184, 186, 187, 188, 190, 192, 195, 198, 201, 203, 204, 207, 208, 209, 212, 213, 217, 218, 220, 221, 224, 226, 229, 230, 233, 234, 237, 238, 241, 244, 246]
def split : Second.Split 14 := ⟨2,12,9,9,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,3),.east⟩
def schedule := 0xf00000100000100200000100200000000100200000000100200000000100200000100000100200000000100000000100200300000000100200000000000100200000000100000100200000100200000100200000100000100000000000100000100200000100200300000100200300400500600000100000000000000100200300000100000000100000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 248 schedule :=
  Lift.checked (k:=247) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 158, 159, 161, 165, 166, 167, 168, 170, 177, 181, 184, 186, 187, 188, 190, 192, 195, 198, 201, 203, 204, 207, 208, 209, 212, 213, 217, 218, 220, 221, 224, 226, 229, 230, 233, 234, 237, 238, 241, 244, 246]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=247) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 158, 159, 161, 165, 166, 167, 168, 170, 177, 181, 184, 186, 187, 188, 190, 192, 195, 198, 201, 203, 204, 207, 208, 209, 212, 213, 217, 218, 220, 221, 224, 226, 229, 230, 233, 234, 237, 238, 241, 244, 246]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 248 schedule 12446 (start 21) gridRef16x579 := runRef16x579

theorem grid : Lift.gate 248 34 21 frame split 93486
    (Carrier.stop 248 schedule gridRef16x579) = true := by decide +kernel

theorem entered : Lift.Entry rule 93486 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-19,39,46⟩ 247 21 93486
    (Carrier.stop 248 schedule gridRef16x579) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 93486 ≤ 247 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 93486 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 246 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 158, 159, 161, 165, 166, 167, 168, 170, 177, 181, 184, 186, 187, 188, 190, 192, 195, 198, 201, 203, 204, 207, 208, 209, 212, 213, 217, 218, 220, 221, 224, 226, 229, 230, 233, 234, 237, 238, 241, 244, 246]

theorem transferred : RawEntry witness split 93486 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 93486 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 93486 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=93486) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (93486+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=93486) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 247 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 93486 frame ∧
      Highway (fun i => orbit v (93486+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=247) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x579
