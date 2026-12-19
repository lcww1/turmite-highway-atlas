import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x065 239 0xf00000100000100000000100200300000000000000000000000100200000000100200000000100000000000000000000000000000100200300400000000000100000000000100200000000100000000100200300400500000000000000000000100200300000000000100200300000000100000100000000100200000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 19 "" 16384 8389
#last_grid gridRef16x065 runRef16x065

namespace Ref16x065
def rule := Lift.literal 238 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 186, 187, 189, 190, 193, 194, 195, 197, 198, 199, 204, 205, 206, 207, 208, 209, 210, 211, 212, 214, 215, 218, 219, 222, 223, 224, 225, 226, 227, 228, 232, 233, 235, 237]
def split : Second.Split 14 := ⟨0,4,5,11,8,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,2),.east⟩
def schedule := 0xf00000100000100000000100200300000000000000000000000100200000000100200000000100000000000000000000000000000100200300400000000000100000000000100200000000100000000100200300400500000000000000000000100200300000000000100200300000000100000100000000100200000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 239 schedule :=
  Lift.checked (k:=238) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 186, 187, 189, 190, 193, 194, 195, 197, 198, 199, 204, 205, 206, 207, 208, 209, 210, 211, 212, 214, 215, 218, 219, 222, 223, 224, 225, 226, 227, 228, 232, 233, 235, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=238) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 186, 187, 189, 190, 193, 194, 195, 197, 198, 199, 204, 205, 206, 207, 208, 209, 210, 211, 212, 214, 215, 218, 219, 222, 223, 224, 225, 226, 227, 228, 232, 233, 235, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 239 schedule 8389 (start 19) gridRef16x065 := runRef16x065

theorem grid : Lift.gate 239 33 19 frame split 69232
    (Carrier.stop 239 schedule gridRef16x065) = true := by decide +kernel

theorem entered : Lift.Entry rule 69232 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-19,37,45⟩ 238 19 69232
    (Carrier.stop 239 schedule gridRef16x065) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 69232 ≤ 238 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 69232 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 186, 187, 189, 190, 193, 194, 195, 197, 198, 199, 204, 205, 206, 207, 208, 209, 210, 211, 212, 214, 215, 218, 219, 222, 223, 224, 225, 226, 227, 228, 232, 233, 235, 237]

theorem transferred : RawEntry witness split 69232 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 69232 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 69232 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=69232) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (69232+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=69232) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 238 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 69232 frame ∧
      Highway (fun i => orbit v (69232+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=238) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x065
