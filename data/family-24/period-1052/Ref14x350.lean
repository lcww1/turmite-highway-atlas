import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x350 183 0xd00e00f01001100000000100000000000100000000000100200300000000000000000100200300000000100200000100200300400000100200300400500000000100000000000000000100200300000100200300400500000100200000000000000100200000100200300000000000000100000100200000100200000000000000000100000100000000100200000100000100200000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 13 "" 16384 3735
#last_grid gridRef14x350 runRef14x350

namespace Ref14x350
def rule := Lift.literal 182 [12, 26, 40, 54, 68, 81, 82, 83, 86, 88, 91, 92, 94, 96, 97, 98, 99, 100, 103, 106, 108, 109, 110, 111, 115, 118, 119, 120, 121, 124, 130, 134, 135, 136, 137, 138, 140, 141, 147, 152, 155, 156, 160, 161, 162, 163, 164, 168, 169, 170, 172, 173, 174, 176, 177]
def split : Second.Split 12 := ⟨2,4,12,7,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00e00f01001100000000100000000000100000000000100200300000000000000000100200300000000100200000100200300400000100200300400500000000100000000000000000100200300000100200300400500000100200000000000000100200000100200300000000000000100000100200000100200000000000000000100000100000000100200000100000100200000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 183 schedule :=
  Lift.checked (k:=182) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 86, 88, 91, 92, 94, 96, 97, 98, 99, 100, 103, 106, 108, 109, 110, 111, 115, 118, 119, 120, 121, 124, 130, 134, 135, 136, 137, 138, 140, 141, 147, 152, 155, 156, 160, 161, 162, 163, 164, 168, 169, 170, 172, 173, 174, 176, 177]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=182) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 86, 88, 91, 92, 94, 96, 97, 98, 99, 100, 103, 106, 108, 109, 110, 111, 115, 118, 119, 120, 121, 124, 130, 134, 135, 136, 137, 138, 140, 141, 147, 152, 155, 156, 160, 161, 162, 163, 164, 168, 169, 170, 172, 173, 174, 176, 177]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 183 schedule 3735 (start 13) gridRef14x350 := runRef14x350

theorem grid : Lift.gate 183 13 13 frame split 37639
    (Carrier.stop 183 schedule gridRef14x350) = true := by decide +kernel

theorem entered : Lift.Entry rule 37639 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-18,30,35⟩ 182 13 37639
    (Carrier.stop 183 schedule gridRef14x350) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37639 ≤ 182 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37639 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 177 [12, 26, 40, 54, 68, 81, 82, 83, 86, 88, 91, 92, 94, 96, 97, 98, 99, 100, 103, 106, 108, 109, 110, 111, 115, 118, 119, 120, 121, 124, 130, 134, 135, 136, 137, 138, 140, 141, 147, 152, 155, 156, 160, 161, 162, 163, 164, 168, 169, 170, 172, 173, 174, 176, 177]

theorem transferred : RawEntry witness split 37639 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37639 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37639 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=37639) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37639+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=37639) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 182 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37639 frame ∧
      Highway (fun i => orbit v (37639+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=182) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x350
