import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x245 247 0xf00000000100200000100200300000000000000100200000000100200000100000000000000000000100000000100200300000000100200000000000100200000000100000100200000100200000100200000100000100000000000100000100200000100200300000100200300400500600000100000000000000100200300000100000000100000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 19 "" 16384 12412
#last_grid gridRef16x245 runRef16x245

namespace Ref16x245
def rule := Lift.literal 246 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 158, 159, 161, 165, 166, 167, 168, 170, 177, 181, 184, 186, 187, 188, 190, 192, 195, 198, 201, 203, 204, 207, 208, 209, 212, 213, 217, 218, 220, 221, 222, 223, 224, 225, 227, 230, 231, 234, 235, 236, 237, 241, 244, 245]
def split : Second.Split 14 := ⟨10,9,9,1,3,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,3),.east⟩
def schedule := 0xf00000000100200000100200300000000000000100200000000100200000100000000000000000000100000000100200300000000100200000000000100200000000100000100200000100200000100200000100000100000000000100000100200000100200300000100200300400500600000100000000000000100200300000100000000100000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 247 schedule :=
  Lift.checked (k:=246) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 158, 159, 161, 165, 166, 167, 168, 170, 177, 181, 184, 186, 187, 188, 190, 192, 195, 198, 201, 203, 204, 207, 208, 209, 212, 213, 217, 218, 220, 221, 222, 223, 224, 225, 227, 230, 231, 234, 235, 236, 237, 241, 244, 245]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=246) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 158, 159, 161, 165, 166, 167, 168, 170, 177, 181, 184, 186, 187, 188, 190, 192, 195, 198, 201, 203, 204, 207, 208, 209, 212, 213, 217, 218, 220, 221, 222, 223, 224, 225, 227, 230, 231, 234, 235, 236, 237, 241, 244, 245]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 247 schedule 12412 (start 19) gridRef16x245 := runRef16x245

theorem grid : Lift.gate 247 32 19 frame split 89858
    (Carrier.stop 247 schedule gridRef16x245) = true := by decide +kernel

theorem entered : Lift.Entry rule 89858 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-17,39,44⟩ 246 19 89858
    (Carrier.stop 247 schedule gridRef16x245) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 89858 ≤ 246 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 89858 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 245 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 158, 159, 161, 165, 166, 167, 168, 170, 177, 181, 184, 186, 187, 188, 190, 192, 195, 198, 201, 203, 204, 207, 208, 209, 212, 213, 217, 218, 220, 221, 222, 223, 224, 225, 227, 230, 231, 234, 235, 236, 237, 241, 244, 245]

theorem transferred : RawEntry witness split 89858 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 89858 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 89858 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=89858) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (89858+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=89858) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 246 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 89858 frame ∧
      Highway (fun i => orbit v (89858+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=246) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x245
