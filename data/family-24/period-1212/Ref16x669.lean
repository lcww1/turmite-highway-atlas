import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x669 243 0xf01001101200000100000100200000000100000000100000100200000000000100000100200000000100000100200000000100000100200300400000000000000000000100200000000000100200000100000000100000100000000100000000000000000000100200300000000000100200300000000100000100000000100200000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 21 "" 16384 15211
#last_grid gridRef16x669 runRef16x669

namespace Ref16x669
def rule := Lift.literal 242 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 188, 190, 193, 194, 195, 198, 199, 200, 201, 202, 203, 208, 210, 211, 214, 216, 217, 220, 222, 223, 224, 227, 229, 230, 232, 233, 236, 238]
def split : Second.Split 14 := ⟨8,7,5,3,5,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,2),.east⟩
def schedule := 0xf01001101200000100000100200000000100000000100000100200000000000100000100200000000100000100200000000100000100200300400000000000000000000100200000000000100200000100000000100000100000000100000000000000000000100200300000000000100200300000000100000100000000100200000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 243 schedule :=
  Lift.checked (k:=242) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 188, 190, 193, 194, 195, 198, 199, 200, 201, 202, 203, 208, 210, 211, 214, 216, 217, 220, 222, 223, 224, 227, 229, 230, 232, 233, 236, 238]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=242) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 188, 190, 193, 194, 195, 198, 199, 200, 201, 202, 203, 208, 210, 211, 214, 216, 217, 220, 222, 223, 224, 227, 229, 230, 232, 233, 236, 238]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 243 schedule 15211 (start 21) gridRef16x669 := runRef16x669

theorem grid : Lift.gate 243 34 21 frame split 98868
    (Carrier.stop 243 schedule gridRef16x669) = true := by decide +kernel

theorem entered : Lift.Entry rule 98868 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-20,41,50⟩ 242 21 98868
    (Carrier.stop 243 schedule gridRef16x669) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 98868 ≤ 242 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 98868 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 238 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 188, 190, 193, 194, 195, 198, 199, 200, 201, 202, 203, 208, 210, 211, 214, 216, 217, 220, 222, 223, 224, 227, 229, 230, 232, 233, 236, 238]

theorem transferred : RawEntry witness split 98868 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 98868 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 98868 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=98868) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (98868+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=98868) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 242 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 98868 frame ∧
      Highway (fun i => orbit v (98868+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=242) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x669
