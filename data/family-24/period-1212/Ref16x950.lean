import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x950 239 0xf00000100000000000100200300400500600000000100000100200000100000000000000100200300400000000000100200000000000100200300000100000000100200000100000100200000100000100200000000100000000000000000000100200300000000000100200300000000100000100000000100200000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 23 "" 16384 11059
#last_grid gridRef16x950 runRef16x950

namespace Ref16x950
def rule := Lift.literal 238 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 186, 188, 191, 193, 196, 197, 199, 203, 204, 205, 208, 209, 210, 215, 216, 217, 218, 220, 223, 225, 226, 233, 234, 235, 237]
def split : Second.Split 14 := ⟨4,11,5,7,1,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,2),.east⟩
def schedule := 0xf00000100000000000100200300400500600000000100000100200000100000000000000100200300400000000000100200000000000100200300000100000000100200000100000100200000100000100200000000100000000000000000000100200300000000000100200300000000100000100000000100200000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 239 schedule :=
  Lift.checked (k:=238) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 186, 188, 191, 193, 196, 197, 199, 203, 204, 205, 208, 209, 210, 215, 216, 217, 218, 220, 223, 225, 226, 233, 234, 235, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=238) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 186, 188, 191, 193, 196, 197, 199, 203, 204, 205, 208, 209, 210, 215, 216, 217, 218, 220, 223, 225, 226, 233, 234, 235, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 239 schedule 11059 (start 23) gridRef16x950 := runRef16x950

theorem grid : Lift.gate 239 42 23 frame split 89772
    (Carrier.stop 239 schedule gridRef16x950) = true := by decide +kernel

theorem entered : Lift.Entry rule 89772 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-28,41,54⟩ 238 23 89772
    (Carrier.stop 239 schedule gridRef16x950) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 89772 ≤ 238 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 89772 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 186, 188, 191, 193, 196, 197, 199, 203, 204, 205, 208, 209, 210, 215, 216, 217, 218, 220, 223, 225, 226, 233, 234, 235, 237]

theorem transferred : RawEntry witness split 89772 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 89772 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 89772 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=89772) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (89772+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=89772) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 238 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 89772 frame ∧
      Highway (fun i => orbit v (89772+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=238) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x950
