import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x309 250 0xf00000100000100000100000100200000100200300000000100200300000000000100200000000100200300400000100200300400500600000000000000000000100000100200000100200300400500600000100000100000000000100200300000000100200300000100200000000100200000100200300000000000100000100200000000000000100200000000100000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 23 "" 16384 14284
#last_grid gridRef16x309 runRef16x309

namespace Ref16x309
def rule := Lift.literal 249 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 180, 184, 185, 189, 190, 191, 193, 195, 202, 205, 207, 208, 209, 210, 211, 212, 219, 224, 225, 228, 229, 230, 234, 235, 239, 242, 244, 246, 248]
def split : Second.Split 14 := ⟨1,7,9,10,5,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,3),.east⟩
def schedule := 0xf00000100000100000100000100200000100200300000000100200300000000000100200000000100200300400000100200300400500600000000000000000000100000100200000100200300400500600000100000100000000000100200300000000100200300000100200000000100200000100200300000000000100000100200000000000000100200000000100000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 250 schedule :=
  Lift.checked (k:=249) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 180, 184, 185, 189, 190, 191, 193, 195, 202, 205, 207, 208, 209, 210, 211, 212, 219, 224, 225, 228, 229, 230, 234, 235, 239, 242, 244, 246, 248]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=249) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 180, 184, 185, 189, 190, 191, 193, 195, 202, 205, 207, 208, 209, 210, 211, 212, 219, 224, 225, 228, 229, 230, 234, 235, 239, 242, 244, 246, 248]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 250 schedule 14284 (start 23) gridRef16x309 := runRef16x309

theorem grid : Lift.gate 250 40 23 frame split 103214
    (Carrier.stop 250 schedule gridRef16x309) = true := by decide +kernel

theorem entered : Lift.Entry rule 103214 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-25,43,51⟩ 249 23 103214
    (Carrier.stop 250 schedule gridRef16x309) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 103214 ≤ 249 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 103214 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 248 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 180, 184, 185, 189, 190, 191, 193, 195, 202, 205, 207, 208, 209, 210, 211, 212, 219, 224, 225, 228, 229, 230, 234, 235, 239, 242, 244, 246, 248]

theorem transferred : RawEntry witness split 103214 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 103214 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 103214 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=103214) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (103214+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=103214) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 249 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 103214 frame ∧
      Highway (fun i => orbit v (103214+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=249) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x309
