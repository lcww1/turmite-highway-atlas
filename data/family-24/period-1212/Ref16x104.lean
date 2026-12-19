import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x104 167 0xf00000100000100200000100000000000000000000000000100000100200000000000100200000100200300400000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 25 "" 16384 3238
#last_grid gridRef16x104 runRef16x104

namespace Ref16x104
def rule := Lift.literal 166 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 144, 145, 146, 149, 151, 152, 153, 154, 155, 156, 157, 158, 160, 163, 165]
def split : Second.Split 14 := ⟨0,6,14,11,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0xf00000100000100200000100000000000000000000000000100000100200000000000100200000100200300400000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 167 schedule :=
  Lift.checked (k:=166) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 144, 145, 146, 149, 151, 152, 153, 154, 155, 156, 157, 158, 160, 163, 165]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=166) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 144, 145, 146, 149, 151, 152, 153, 154, 155, 156, 157, 158, 160, 163, 165]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 167 schedule 3238 (start 25) gridRef16x104 := runRef16x104

theorem grid : Lift.gate 167 18 25 frame split 32861
    (Carrier.stop 167 schedule gridRef16x104) = true := by decide +kernel

theorem entered : Lift.Entry rule 32861 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-12,33,27⟩ 166 25 32861
    (Carrier.stop 167 schedule gridRef16x104) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32861 ≤ 166 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32861 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 144, 145, 146, 149, 151, 152, 153, 154, 155, 156, 157, 158, 160, 163, 165]

theorem transferred : RawEntry witness split 32861 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32861 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32861 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=32861) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32861+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=32861) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 166 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32861 frame ∧
      Highway (fun i => orbit v (32861+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=166) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x104
