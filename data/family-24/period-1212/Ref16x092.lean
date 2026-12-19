import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x092 234 0xf00000100200000000000000100000000000000000100000000000100000100000100200300400000100200300000000100000000000100000000100200300000100000100000000100000000000100200300000000000000000000100200300000100200300400500000100200300400000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 27 "" 16384 16131
#last_grid gridRef16x092 runRef16x092

namespace Ref16x092
def rule := Lift.literal 233 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 169, 173, 174, 175, 176, 177, 178, 182, 183, 184, 186, 187, 189, 191, 195, 196, 198, 199, 200, 202, 203, 207, 212, 214, 216, 217, 218, 220, 221, 222, 223, 224, 226, 227, 228, 229, 232]
def split : Second.Split 14 := ⟨0,6,2,11,6,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,2),.east⟩
def schedule := 0xf00000100200000000000000100000000000000000100000000000100000100000100200300400000100200300000000100000000000100000000100200300000100000100000000100000000000100200300000000000000000000100200300000100200300400500000100200300400000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 234 schedule :=
  Lift.checked (k:=233) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 169, 173, 174, 175, 176, 177, 178, 182, 183, 184, 186, 187, 189, 191, 195, 196, 198, 199, 200, 202, 203, 207, 212, 214, 216, 217, 218, 220, 221, 222, 223, 224, 226, 227, 228, 229, 232]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=233) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 169, 173, 174, 175, 176, 177, 178, 182, 183, 184, 186, 187, 189, 191, 195, 196, 198, 199, 200, 202, 203, 207, 212, 214, 216, 217, 218, 220, 221, 222, 223, 224, 226, 227, 228, 229, 232]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 234 schedule 16131 (start 27) gridRef16x092 := runRef16x092

theorem grid : Lift.gate 234 36 27 frame split 125364
    (Carrier.stop 234 schedule gridRef16x092) = true := by decide +kernel

theorem entered : Lift.Entry rule 125364 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-22,47,52⟩ 233 27 125364
    (Carrier.stop 234 schedule gridRef16x092) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 125364 ≤ 233 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 125364 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 232 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 169, 173, 174, 175, 176, 177, 178, 182, 183, 184, 186, 187, 189, 191, 195, 196, 198, 199, 200, 202, 203, 207, 212, 214, 216, 217, 218, 220, 221, 222, 223, 224, 226, 227, 228, 229, 232]

theorem transferred : RawEntry witness split 125364 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 125364 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 125364 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=125364) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (125364+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=125364) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 233 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 125364 frame ∧
      Highway (fun i => orbit v (125364+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=233) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x092
