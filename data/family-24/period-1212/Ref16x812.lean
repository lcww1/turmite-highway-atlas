import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x812 180 0xf00000100000000100000100000000000100200300000100200000000100200300000100200000000100200000000000000100200300400500000000100200000100000000000000000000100200000000000000100000000000000000100000100200000100000100200300000000100200000100000000100000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 25 "" 16384 5903
#last_grid gridRef16x812 runRef16x812

namespace Ref16x812
def rule := Lift.literal 179 [14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 147, 148, 149, 150, 153, 154, 157, 161, 162, 165, 169, 170, 171, 173, 175, 176, 178]
def split : Second.Split 14 := ⟨4,2,2,7,10,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xf00000100000000100000100000000000100200300000100200000000100200300000100200000000100200000000000000100200300400500000000100200000100000000000000000000100200000000000000100000000000000000100000100200000100000100200300000000100200000100000000100000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 147, 148, 149, 150, 153, 154, 157, 161, 162, 165, 169, 170, 171, 173, 175, 176, 178]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=179) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 147, 148, 149, 150, 153, 154, 157, 161, 162, 165, 169, 170, 171, 173, 175, 176, 178]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 5903 (start 25) gridRef16x812 := runRef16x812

theorem grid : Lift.gate 180 13 25 frame split 54347
    (Carrier.stop 180 schedule gridRef16x812) = true := by decide +kernel

theorem entered : Lift.Entry rule 54347 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-12,40,33⟩ 179 25 54347
    (Carrier.stop 180 schedule gridRef16x812) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54347 ≤ 179 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54347 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 178 [14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 147, 148, 149, 150, 153, 154, 157, 161, 162, 165, 169, 170, 171, 173, 175, 176, 178]

theorem transferred : RawEntry witness split 54347 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54347 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54347 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=54347) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54347+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=54347) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 179 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54347 frame ∧
      Highway (fun i => orbit v (54347+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=179) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x812
