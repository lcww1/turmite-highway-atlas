import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x025 175 0xd00000100000100200300400500000100000000000100200000000100000000100000000000000000100000000000100000000000100000100200000100200000100000100200300400500600700800900a00000000100200000100000100000000100000000100200300000100200300400000000000100000100000000100200300000100000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 23 "" 16384 5706
#last_grid gridRef14x025 runRef14x025

namespace Ref14x025
def rule := Lift.literal 174 [12, 26, 40, 54, 68, 83, 84, 85, 87, 91, 92, 94, 96, 97, 98, 103, 107, 108, 110, 111, 113, 115, 118, 119, 130, 132, 135, 138, 140, 141, 142, 144, 145, 146, 148, 149, 150, 151, 152, 154, 155, 157, 158, 161, 162, 163, 165, 171, 173]
def split : Second.Split 12 := ⟨9,9,0,0,1,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xd00000100000100200300400500000100000000000100200000000100000000100000000000000000100000000000100000000000100000100200000100200000100000100200300400500600700800900a00000000100200000100000100000000100000000100200300000100200300400000000000100000100000000100200300000100000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 175 schedule :=
  Lift.checked (k:=174) (rs:=[12, 26, 40, 54, 68, 83, 84, 85, 87, 91, 92, 94, 96, 97, 98, 103, 107, 108, 110, 111, 113, 115, 118, 119, 130, 132, 135, 138, 140, 141, 142, 144, 145, 146, 148, 149, 150, 151, 152, 154, 155, 157, 158, 161, 162, 163, 165, 171, 173]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=174) (rs:=[12, 26, 40, 54, 68, 83, 84, 85, 87, 91, 92, 94, 96, 97, 98, 103, 107, 108, 110, 111, 113, 115, 118, 119, 130, 132, 135, 138, 140, 141, 142, 144, 145, 146, 148, 149, 150, 151, 152, 154, 155, 157, 158, 161, 162, 163, 165, 171, 173]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 175 schedule 5706 (start 23) gridRef14x025 := runRef14x025

theorem grid : Lift.gate 175 13 23 frame split 63405
    (Carrier.stop 175 schedule gridRef14x025) = true := by decide +kernel

theorem entered : Lift.Entry rule 63405 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-21,43,40⟩ 174 23 63405
    (Carrier.stop 175 schedule gridRef14x025) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 63405 ≤ 174 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 63405 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 173 [12, 26, 40, 54, 68, 83, 84, 85, 87, 91, 92, 94, 96, 97, 98, 103, 107, 108, 110, 111, 113, 115, 118, 119, 130, 132, 135, 138, 140, 141, 142, 144, 145, 146, 148, 149, 150, 151, 152, 154, 155, 157, 158, 161, 162, 163, 165, 171, 173]

theorem transferred : RawEntry witness split 63405 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 63405 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 63405 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=63405) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (63405+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=63405) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 174 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 63405 frame ∧
      Highway (fun i => orbit v (63405+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=174) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x025
