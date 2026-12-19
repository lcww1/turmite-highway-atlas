import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x035 236 0xf00000100000000100000000000000000100200000000100200300000100200300000100200000100000000100000000100200000000100200000100000000000100200300000000000100000100200000100000000100200000100200000100200300400000100200000100200300400500600000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 20 "" 16384 10457
#last_grid gridRef16x035 runRef16x035

namespace Ref16x035
def rule := Lift.literal 235 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 165, 168, 173, 176, 179, 180, 182, 185, 187, 188, 189, 193, 194, 195, 197, 200, 201, 204, 205, 207, 208, 210, 213, 217, 221, 222, 225, 226, 227, 228, 229, 231, 232, 234]
def split : Second.Split 14 := ⟨0,2,5,11,10,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,2),.east⟩
def schedule := 0xf00000100000000100000000000000000100200000000100200300000100200300000100200000100000000100000000100200000000100200000100000000000100200300000000000100000100200000100000000100200000100200000100200300400000100200000100200300400500600000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 236 schedule :=
  Lift.checked (k:=235) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 165, 168, 173, 176, 179, 180, 182, 185, 187, 188, 189, 193, 194, 195, 197, 200, 201, 204, 205, 207, 208, 210, 213, 217, 221, 222, 225, 226, 227, 228, 229, 231, 232, 234]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=235) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 165, 168, 173, 176, 179, 180, 182, 185, 187, 188, 189, 193, 194, 195, 197, 200, 201, 204, 205, 207, 208, 210, 213, 217, 221, 222, 225, 226, 227, 228, 229, 231, 232, 234]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 236 schedule 10457 (start 20) gridRef16x035 := runRef16x035

theorem grid : Lift.gate 236 35 20 frame split 82908
    (Carrier.stop 236 schedule gridRef16x035) = true := by decide +kernel

theorem entered : Lift.Entry rule 82908 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-21,38,50⟩ 235 20 82908
    (Carrier.stop 236 schedule gridRef16x035) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 82908 ≤ 235 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 82908 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 234 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 165, 168, 173, 176, 179, 180, 182, 185, 187, 188, 189, 193, 194, 195, 197, 200, 201, 204, 205, 207, 208, 210, 213, 217, 221, 222, 225, 226, 227, 228, 229, 231, 232, 234]

theorem transferred : RawEntry witness split 82908 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 82908 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 82908 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=82908) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (82908+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=82908) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 235 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 82908 frame ∧
      Highway (fun i => orbit v (82908+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=235) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x035
