import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x744 246 0xf00000100000000100200300400500000100000000000000100200300000000100000100000000000000100200000100200300000100200000100000100200300400000000100200300400000000100000100000100200300400500600700800900a00000100000000100200000100200300000000000100000100200000000000000100200000000100000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 24 "" 16384 17340
#last_grid gridRef16x744 runRef16x744

namespace Ref16x744
def rule := Lift.literal 245 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 179, 190, 192, 194, 195, 200, 201, 206, 208, 211, 215, 218, 219, 220, 221, 223, 225, 226, 230, 231, 232, 233, 235, 241, 242, 244]
def split : Second.Split 14 := ⟨3,10,9,8,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,1),.east⟩
def schedule := 0xf00000100000000100200300400500000100000000000000100200300000000100000100000000000000100200000100200300000100200000100000100200300400000000100200300400000000100000100000100200300400500600700800900a00000100000000100200000100200300000000000100000100200000000000000100200000000100000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 246 schedule :=
  Lift.checked (k:=245) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 179, 190, 192, 194, 195, 200, 201, 206, 208, 211, 215, 218, 219, 220, 221, 223, 225, 226, 230, 231, 232, 233, 235, 241, 242, 244]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=245) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 179, 190, 192, 194, 195, 200, 201, 206, 208, 211, 215, 218, 219, 220, 221, 223, 225, 226, 230, 231, 232, 233, 235, 241, 242, 244]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 246 schedule 17340 (start 24) gridRef16x744 := runRef16x744

theorem grid : Lift.gate 246 37 24 frame split 122478
    (Carrier.stop 246 schedule gridRef16x744) = true := by decide +kernel

theorem entered : Lift.Entry rule 122478 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-24,44,51⟩ 245 24 122478
    (Carrier.stop 246 schedule gridRef16x744) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 122478 ≤ 245 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 122478 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 244 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 179, 190, 192, 194, 195, 200, 201, 206, 208, 211, 215, 218, 219, 220, 221, 223, 225, 226, 230, 231, 232, 233, 235, 241, 242, 244]

theorem transferred : RawEntry witness split 122478 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 122478 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 122478 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=122478) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (122478+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=122478) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 245 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 122478 frame ∧
      Highway (fun i => orbit v (122478+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=245) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x744
