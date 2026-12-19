import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x170 210 0xf00000000100000000000000100200300400000100200300000100200300400500000100200000100200300400500600700000100200000100000000000100000100000000100200300400500000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 17 "" 16384 7769
#last_grid gridRef16x170 runRef16x170

namespace Ref16x170
def rule := Lift.literal 209 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 164, 165, 167, 169, 170, 171, 173, 176, 184, 187, 193, 197, 202, 203, 204, 205, 207, 208]
def split : Second.Split 14 := ⟨0,11,5,11,1,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,2),.east⟩
def schedule := 0xf00000000100000000000000100200300400000100200300000100200300400500000100200000100200300400500600700000100200000100000000000100000100000000100200300400500000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 210 schedule :=
  Lift.checked (k:=209) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 164, 165, 167, 169, 170, 171, 173, 176, 184, 187, 193, 197, 202, 203, 204, 205, 207, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=209) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 164, 165, 167, 169, 170, 171, 173, 176, 184, 187, 193, 197, 202, 203, 204, 205, 207, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 210 schedule 7769 (start 17) gridRef16x170 := runRef16x170

theorem grid : Lift.gate 210 33 17 frame split 67840
    (Carrier.stop 210 schedule gridRef16x170) = true := by decide +kernel

theorem entered : Lift.Entry rule 67840 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-19,35,45⟩ 209 17 67840
    (Carrier.stop 210 schedule gridRef16x170) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67840 ≤ 209 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67840 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 208 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 164, 165, 167, 169, 170, 171, 173, 176, 184, 187, 193, 197, 202, 203, 204, 205, 207, 208]

theorem transferred : RawEntry witness split 67840 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67840 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67840 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=67840) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67840+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=67840) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 209 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67840 frame ∧
      Highway (fun i => orbit v (67840+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=209) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x170
