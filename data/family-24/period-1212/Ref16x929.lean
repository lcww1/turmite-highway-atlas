import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x929 153 0xf00000000000100200300400500600000100000000100000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 11 "" 16384 1633
#last_grid gridRef16x929 runRef16x929

namespace Ref16x929
def rule := Lift.literal 152 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 140, 142, 149, 150, 151]
def split : Second.Split 14 := ⟨4,9,14,7,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xf00000000000100200300400500600000100000000100000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 153 schedule :=
  Lift.checked (k:=152) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 140, 142, 149, 150, 151]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=152) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 140, 142, 149, 150, 151]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 153 schedule 1633 (start 11) gridRef16x929 := runRef16x929

theorem grid : Lift.gate 153 13 11 frame split 23479
    (Carrier.stop 153 schedule gridRef16x929) = true := by decide +kernel

theorem entered : Lift.Entry rule 23479 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,27,27⟩ 152 11 23479
    (Carrier.stop 153 schedule gridRef16x929) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23479 ≤ 152 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23479 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 151 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 140, 142, 149, 150, 151]

theorem transferred : RawEntry witness split 23479 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23479 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23479 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=23479) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23479+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=23479) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 152 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23479 frame ∧
      Highway (fun i => orbit v (23479+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=152) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x929
