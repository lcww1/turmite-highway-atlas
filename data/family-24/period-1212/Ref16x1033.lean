import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1033 222 0xf01000000100200300400000100000000000000100000000000000000000000100000100200300400000000100000100000000100000000100200000000100000100200300000100000000000100200300400500600700000100200000100200300000000000100200300400000000100200300400000100000100000000100200300000000000000000000100000100000000000100000100000100200000000100000100200000100000100000000100000000100200000000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 29 "" 16384 8532
#last_grid gridRef16x1033 runRef16x1033

namespace Ref16x1033
def rule := Lift.literal 221 [14, 30, 46, 62, 78, 93, 94, 97, 98, 99, 102, 103, 105, 106, 108, 110, 113, 115, 116, 119, 121, 123, 124, 125, 127, 129, 130, 131, 132, 133, 134, 138, 139, 141, 143, 148, 149, 154, 155, 156, 160, 163, 171, 172, 173, 175, 179, 181, 182, 185, 186, 188, 189, 191, 193, 194, 199, 201, 202, 203, 204, 205, 206, 207, 209, 210, 211, 212, 214, 219]
def split : Second.Split 14 := ⟨6,9,1,5,3,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-13),.east⟩
def schedule := 0xf01000000100200300400000100000000000000100000000000000000000000100000100200300400000000100000100000000100000000100200000000100000100200300000100000000000100200300400500600700000100200000100200300000000000100200300400000000100200300400000100000100000000100200300000000000000000000100000100000000000100000100000100200000000100000100200000100000100000000100000000100200000000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 222 schedule :=
  Lift.checked (k:=221) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 99, 102, 103, 105, 106, 108, 110, 113, 115, 116, 119, 121, 123, 124, 125, 127, 129, 130, 131, 132, 133, 134, 138, 139, 141, 143, 148, 149, 154, 155, 156, 160, 163, 171, 172, 173, 175, 179, 181, 182, 185, 186, 188, 189, 191, 193, 194, 199, 201, 202, 203, 204, 205, 206, 207, 209, 210, 211, 212, 214, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=221) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 99, 102, 103, 105, 106, 108, 110, 113, 115, 116, 119, 121, 123, 124, 125, 127, 129, 130, 131, 132, 133, 134, 138, 139, 141, 143, 148, 149, 154, 155, 156, 160, 163, 171, 172, 173, 175, 179, 181, 182, 185, 186, 188, 189, 191, 193, 194, 199, 201, 202, 203, 204, 205, 206, 207, 209, 210, 211, 212, 214, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 222 schedule 8532 (start 29) gridRef16x1033 := runRef16x1033

theorem grid : Lift.gate 222 15 29 frame split 72270
    (Carrier.stop 222 schedule gridRef16x1033) = true := by decide +kernel

theorem entered : Lift.Entry rule 72270 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-16,46,38⟩ 221 29 72270
    (Carrier.stop 222 schedule gridRef16x1033) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 72270 ≤ 221 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 72270 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [14, 30, 46, 62, 78, 93, 94, 97, 98, 99, 102, 103, 105, 106, 108, 110, 113, 115, 116, 119, 121, 123, 124, 125, 127, 129, 130, 131, 132, 133, 134, 138, 139, 141, 143, 148, 149, 154, 155, 156, 160, 163, 171, 172, 173, 175, 179, 181, 182, 185, 186, 188, 189, 191, 193, 194, 199, 201, 202, 203, 204, 205, 206, 207, 209, 210, 211, 212, 214, 219]

theorem transferred : RawEntry witness split 72270 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 72270 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 72270 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=72270) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (72270+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=72270) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 221 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 72270 frame ∧
      Highway (fun i => orbit v (72270+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=221) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1033
