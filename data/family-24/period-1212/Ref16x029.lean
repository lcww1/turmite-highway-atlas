import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x029 216 0xf01000000000100000000000000000100200300000000000000000100000000100000100000100200300000000100200000000000000100200000000100200300400000100200000000000100000000000100200300400000000000000100200300400000000000000000000100000100200000100200300000100200300400000000100200300000100200000000100000100000100200000100200300000000000100000000000100200000100000100200000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 20 "" 16384 7124
#last_grid gridRef16x029 runRef16x029

namespace Ref16x029
def rule := Lift.literal 215 [14, 30, 46, 62, 78, 96, 99, 101, 104, 105, 106, 108, 109, 110, 114, 117, 119, 121, 122, 125, 129, 130, 135, 139, 142, 144, 145, 146, 147, 148, 149, 154, 155, 156, 157, 162, 163, 164, 166, 167, 168, 171, 176, 177, 180, 181, 182, 183, 186, 187, 191, 193, 195, 196, 198, 199, 200, 201, 202, 206, 207, 208, 209, 210, 212, 213]
def split : Second.Split 14 := ⟨0,1,14,11,11,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,-17),.east⟩
def schedule := 0xf01000000000100000000000000000100200300000000000000000100000000100000100000100200300000000100200000000000000100200000000100200300400000100200000000000100000000000100200300400000000000000100200300400000000000000000000100000100200000100200300000100200300400000000100200300000100200000000100000100000100200000100200300000000000100000000000100200000100000100200000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[14, 30, 46, 62, 78, 96, 99, 101, 104, 105, 106, 108, 109, 110, 114, 117, 119, 121, 122, 125, 129, 130, 135, 139, 142, 144, 145, 146, 147, 148, 149, 154, 155, 156, 157, 162, 163, 164, 166, 167, 168, 171, 176, 177, 180, 181, 182, 183, 186, 187, 191, 193, 195, 196, 198, 199, 200, 201, 202, 206, 207, 208, 209, 210, 212, 213]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=215) (rs:=[14, 30, 46, 62, 78, 96, 99, 101, 104, 105, 106, 108, 109, 110, 114, 117, 119, 121, 122, 125, 129, 130, 135, 139, 142, 144, 145, 146, 147, 148, 149, 154, 155, 156, 157, 162, 163, 164, 166, 167, 168, 171, 176, 177, 180, 181, 182, 183, 186, 187, 191, 193, 195, 196, 198, 199, 200, 201, 202, 206, 207, 208, 209, 210, 212, 213]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 7124 (start 20) gridRef16x029 := runRef16x029

theorem grid : Lift.gate 216 14 20 frame split 63674
    (Carrier.stop 216 schedule gridRef16x029) = true := by decide +kernel

theorem entered : Lift.Entry rule 63674 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-19,31,43⟩ 215 20 63674
    (Carrier.stop 216 schedule gridRef16x029) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 63674 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 63674 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 213 [14, 30, 46, 62, 78, 96, 99, 101, 104, 105, 106, 108, 109, 110, 114, 117, 119, 121, 122, 125, 129, 130, 135, 139, 142, 144, 145, 146, 147, 148, 149, 154, 155, 156, 157, 162, 163, 164, 166, 167, 168, 171, 176, 177, 180, 181, 182, 183, 186, 187, 191, 193, 195, 196, 198, 199, 200, 201, 202, 206, 207, 208, 209, 210, 212, 213]

theorem transferred : RawEntry witness split 63674 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 63674 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 63674 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=63674) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (63674+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=63674) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 63674 frame ∧
      Highway (fun i => orbit v (63674+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x029
