import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x095 238 0xf01001100000000100200000000000000000100200000100000000000000000100200000000100200000000000000100000000000000000000100000100000100200300400000100000100000100000100200000100000000000000000100000100200300000100000000000100000000100200300400000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 22 "" 16384 12767
#last_grid gridRef16x095 runRef16x095

namespace Ref16x095
def rule := Lift.literal 237 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 164, 166, 167, 168, 170, 174, 176, 177, 178, 179, 180, 182, 185, 187, 189, 191, 196, 198, 200, 201, 202, 203, 204, 205, 207, 208, 209, 210, 213, 214, 217, 218, 219, 220, 221, 223, 226, 227, 228, 229, 230, 233, 234]
def split : Second.Split 14 := ⟨0,6,5,11,6,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,2),.east⟩
def schedule := 0xf01001100000000100200000000000000000100200000100000000000000000100200000000100200000000000000100000000000000000000100000100000100200300400000100000100000100000100200000100000000000000000100000100200300000100000000000100000000100200300400000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 164, 166, 167, 168, 170, 174, 176, 177, 178, 179, 180, 182, 185, 187, 189, 191, 196, 198, 200, 201, 202, 203, 204, 205, 207, 208, 209, 210, 213, 214, 217, 218, 219, 220, 221, 223, 226, 227, 228, 229, 230, 233, 234]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=237) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 164, 166, 167, 168, 170, 174, 176, 177, 178, 179, 180, 182, 185, 187, 189, 191, 196, 198, 200, 201, 202, 203, 204, 205, 207, 208, 209, 210, 213, 214, 217, 218, 219, 220, 221, 223, 226, 227, 228, 229, 230, 233, 234]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 12767 (start 22) gridRef16x095 := runRef16x095

theorem grid : Lift.gate 238 32 22 frame split 85820
    (Carrier.stop 238 schedule gridRef16x095) = true := by decide +kernel

theorem entered : Lift.Entry rule 85820 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-18,40,44⟩ 237 22 85820
    (Carrier.stop 238 schedule gridRef16x095) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 85820 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 85820 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 234 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 164, 166, 167, 168, 170, 174, 176, 177, 178, 179, 180, 182, 185, 187, 189, 191, 196, 198, 200, 201, 202, 203, 204, 205, 207, 208, 209, 210, 213, 214, 217, 218, 219, 220, 221, 223, 226, 227, 228, 229, 230, 233, 234]

theorem transferred : RawEntry witness split 85820 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 85820 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 85820 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=85820) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (85820+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=85820) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 85820 frame ∧
      Highway (fun i => orbit v (85820+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x095
