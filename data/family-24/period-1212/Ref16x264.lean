import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x264 245 0xf00000000100000000000100200300000100000100000000100200300000000100200300400000100200300400500600000000000000000000100000100200000100200300400500600000100000100000000000100200300000000100200300000100200000000100200000100200300000000000100000100200000000000000100200000000100000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 25 "" 16384 16176
#last_grid gridRef16x264 runRef16x264

namespace Ref16x264
def rule := Lift.literal 244 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 180, 184, 185, 189, 190, 191, 193, 195, 202, 205, 207, 208, 209, 210, 211, 212, 219, 224, 225, 229, 230, 232, 234, 238, 239, 240, 242, 243]
def split : Second.Split 14 := ⟨1,4,9,10,8,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,3),.east⟩
def schedule := 0xf00000000100000000000100200300000100000100000000100200300000000100200300400000100200300400500600000000000000000000100000100200000100200300400500600000100000100000000000100200300000000100200300000100200000000100200000100200300000000000100000100200000000000000100200000000100000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 245 schedule :=
  Lift.checked (k:=244) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 180, 184, 185, 189, 190, 191, 193, 195, 202, 205, 207, 208, 209, 210, 211, 212, 219, 224, 225, 229, 230, 232, 234, 238, 239, 240, 242, 243]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=244) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 180, 184, 185, 189, 190, 191, 193, 195, 202, 205, 207, 208, 209, 210, 211, 212, 219, 224, 225, 229, 230, 232, 234, 238, 239, 240, 242, 243]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 245 schedule 16176 (start 25) gridRef16x264 := runRef16x264

theorem grid : Lift.gate 245 40 25 frame split 112534
    (Carrier.stop 245 schedule gridRef16x264) = true := by decide +kernel

theorem entered : Lift.Entry rule 112534 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-25,45,54⟩ 244 25 112534
    (Carrier.stop 245 schedule gridRef16x264) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 112534 ≤ 244 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 112534 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 243 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 180, 184, 185, 189, 190, 191, 193, 195, 202, 205, 207, 208, 209, 210, 211, 212, 219, 224, 225, 229, 230, 232, 234, 238, 239, 240, 242, 243]

theorem transferred : RawEntry witness split 112534 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 112534 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 112534 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=112534) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (112534+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=112534) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 244 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 112534 frame ∧
      Highway (fun i => orbit v (112534+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=244) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x264
