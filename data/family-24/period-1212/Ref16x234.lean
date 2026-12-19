import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x234 250 0xf01000000000100000000000100200300000000100200000100000100000100200000100000100000100000000000000100200000100200300000100200000100000100200300400000000100200300400000000100000100000100200300400500600700800900a00000100000000100200000100200300000000000100000100200000000000000100200000000100000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 24 "" 16384 15136
#last_grid gridRef16x234 runRef16x234

namespace Ref16x234
def rule := Lift.literal 249 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 179, 190, 192, 194, 195, 200, 201, 206, 208, 211, 215, 218, 219, 220, 221, 223, 225, 227, 230, 232, 234, 237, 238, 242, 243, 244, 246, 247]
def split : Second.Split 14 := ⟨1,2,9,10,10,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,3),.east⟩
def schedule := 0xf01000000000100000000000100200300000000100200000100000100000100200000100000100000100000000000000100200000100200300000100200000100000100200300400000000100200300400000000100000100000100200300400500600700800900a00000100000000100200000100200300000000000100000100200000000000000100200000000100000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 250 schedule :=
  Lift.checked (k:=249) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 179, 190, 192, 194, 195, 200, 201, 206, 208, 211, 215, 218, 219, 220, 221, 223, 225, 227, 230, 232, 234, 237, 238, 242, 243, 244, 246, 247]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=249) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 179, 190, 192, 194, 195, 200, 201, 206, 208, 211, 215, 218, 219, 220, 221, 223, 225, 227, 230, 232, 234, 237, 238, 242, 243, 244, 246, 247]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 250 schedule 15136 (start 24) gridRef16x234 := runRef16x234

theorem grid : Lift.gate 250 42 24 frame split 111286
    (Carrier.stop 250 schedule gridRef16x234) = true := by decide +kernel

theorem entered : Lift.Entry rule 111286 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-27,44,54⟩ 249 24 111286
    (Carrier.stop 250 schedule gridRef16x234) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 111286 ≤ 249 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 111286 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 247 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 179, 190, 192, 194, 195, 200, 201, 206, 208, 211, 215, 218, 219, 220, 221, 223, 225, 227, 230, 232, 234, 237, 238, 242, 243, 244, 246, 247]

theorem transferred : RawEntry witness split 111286 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 111286 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 111286 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=111286) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (111286+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=111286) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 249 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 111286 frame ∧
      Highway (fun i => orbit v (111286+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=249) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x234
