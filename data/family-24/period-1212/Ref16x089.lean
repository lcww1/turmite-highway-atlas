import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x089 162 0xf01001100000000000000100200300400500600000100200300400500600000000100000100000000000100000100000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 23 "" 16384 3146
#last_grid gridRef16x089 runRef16x089

namespace Ref16x089
def rule := Lift.literal 161 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 134, 135, 136, 138, 140, 141, 148, 155, 156, 157, 158]
def split : Second.Split 14 := ⟨0,5,14,11,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0xf01001100000000000000100200300400500600000100200300400500600000000100000100000000000100000100000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 162 schedule :=
  Lift.checked (k:=161) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 134, 135, 136, 138, 140, 141, 148, 155, 156, 157, 158]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=161) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 134, 135, 136, 138, 140, 141, 148, 155, 156, 157, 158]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 162 schedule 3146 (start 23) gridRef16x089 := runRef16x089

theorem grid : Lift.gate 162 18 23 frame split 31161
    (Carrier.stop 162 schedule gridRef16x089) = true := by decide +kernel

theorem entered : Lift.Entry rule 31161 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-12,31,27⟩ 161 23 31161
    (Carrier.stop 162 schedule gridRef16x089) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31161 ≤ 161 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31161 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 158 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 134, 135, 136, 138, 140, 141, 148, 155, 156, 157, 158]

theorem transferred : RawEntry witness split 31161 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31161 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31161 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=31161) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31161+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=31161) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 161 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31161 frame ∧
      Highway (fun i => orbit v (31161+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=161) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x089
