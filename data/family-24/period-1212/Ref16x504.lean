import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x504 240 0xf00000100200000100000100000100000100200300400000000000100200000100200000000000000100200300000100200300400500000000000000000000100200000000000100200000100000000100000100000000100000000000000000000100200300000000000100200300000000100000100000000100200000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 23 "" 16384 14821
#last_grid gridRef16x504 runRef16x504

namespace Ref16x504
def rule := Lift.literal 239 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 188, 190, 193, 194, 195, 198, 199, 200, 201, 202, 203, 209, 213, 214, 215, 216, 219, 222, 223, 224, 229, 231, 233, 235, 238]
def split : Second.Split 14 := ⟨9,5,5,2,7,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,2),.east⟩
def schedule := 0xf00000100200000100000100000100000100200300400000000000100200000100200000000000000100200300000100200300400500000000000000000000100200000000000100200000100000000100000100000000100000000000000000000100200300000000000100200300000000100000100000000100200000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 188, 190, 193, 194, 195, 198, 199, 200, 201, 202, 203, 209, 213, 214, 215, 216, 219, 222, 223, 224, 229, 231, 233, 235, 238]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=239) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 188, 190, 193, 194, 195, 198, 199, 200, 201, 202, 203, 209, 213, 214, 215, 216, 219, 222, 223, 224, 229, 231, 233, 235, 238]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 14821 (start 23) gridRef16x504 := runRef16x504

theorem grid : Lift.gate 240 34 23 frame split 97476
    (Carrier.stop 240 schedule gridRef16x504) = true := by decide +kernel

theorem entered : Lift.Entry rule 97476 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-20,45,49⟩ 239 23 97476
    (Carrier.stop 240 schedule gridRef16x504) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 97476 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 97476 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 238 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 188, 190, 193, 194, 195, 198, 199, 200, 201, 202, 203, 209, 213, 214, 215, 216, 219, 222, 223, 224, 229, 231, 233, 235, 238]

theorem transferred : RawEntry witness split 97476 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 97476 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 97476 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=97476) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (97476+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=97476) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 97476 frame ∧
      Highway (fun i => orbit v (97476+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x504
