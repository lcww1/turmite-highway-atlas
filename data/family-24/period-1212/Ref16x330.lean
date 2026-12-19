import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x330 163 0xf01001100000000100200300000000100200300000000100000100200300000000100000100200000100200300400500600000100000000100200300400000000100000100000100200300400000000100000000100000000100000100000100200300000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 22 "" 16384 3903
#last_grid gridRef16x330 runRef16x330

namespace Ref16x330
def rule := Lift.literal 162 [14, 30, 46, 62, 78, 93, 96, 100, 102, 104, 105, 107, 108, 110, 111, 116, 118, 120, 121, 126, 127, 129, 136, 139, 141, 142, 146, 148, 149, 153, 154, 158, 159]
def split : Second.Split 14 := ⟨10,3,14,1,9,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-13),.south⟩
def schedule := 0xf01001100000000100200300000000100200300000000100000100200300000000100000100200000100200300400500600000100000000100200300400000000100000100000100200300400000000100000000100000000100000100000100200300000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 163 schedule :=
  Lift.checked (k:=162) (rs:=[14, 30, 46, 62, 78, 93, 96, 100, 102, 104, 105, 107, 108, 110, 111, 116, 118, 120, 121, 126, 127, 129, 136, 139, 141, 142, 146, 148, 149, 153, 154, 158, 159]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=162) (rs:=[14, 30, 46, 62, 78, 93, 96, 100, 102, 104, 105, 107, 108, 110, 111, 116, 118, 120, 121, 126, 127, 129, 136, 139, 141, 142, 146, 148, 149, 153, 154, 158, 159]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 163 schedule 3903 (start 22) gridRef16x330 := runRef16x330

theorem grid : Lift.gate 163 16 22 frame split 46415
    (Carrier.stop 163 schedule gridRef16x330) = true := by decide +kernel

theorem entered : Lift.Entry rule 46415 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-17,34,33⟩ 162 22 46415
    (Carrier.stop 163 schedule gridRef16x330) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46415 ≤ 162 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46415 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 159 [14, 30, 46, 62, 78, 93, 96, 100, 102, 104, 105, 107, 108, 110, 111, 116, 118, 120, 121, 126, 127, 129, 136, 139, 141, 142, 146, 148, 149, 153, 154, 158, 159]

theorem transferred : RawEntry witness split 46415 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46415 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46415 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=46415) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46415+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=46415) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 162 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46415 frame ∧
      Highway (fun i => orbit v (46415+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=162) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x330
