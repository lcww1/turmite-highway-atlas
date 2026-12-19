import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x709 177 0xd00000100000100200000000000100000000000000100000000000000000100000100000100200300000000100200300400000000000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 12 "" 16384 3851
#last_grid gridRef14x709 runRef14x709

namespace Ref14x709
def rule := Lift.literal 176 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 142, 143, 148, 149, 153, 155, 157, 158, 159, 160, 161, 163, 164, 165, 166, 168, 169, 170, 173, 175]
def split : Second.Split 12 := ⟨4,10,7,5,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00000100000100200000000000100000000000000100000000000000000100000100000100200300000000100200300400000000000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 177 schedule :=
  Lift.checked (k:=176) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 142, 143, 148, 149, 153, 155, 157, 158, 159, 160, 161, 163, 164, 165, 166, 168, 169, 170, 173, 175]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=176) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 142, 143, 148, 149, 153, 155, 157, 158, 159, 160, 161, 163, 164, 165, 166, 168, 169, 170, 173, 175]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 177 schedule 3851 (start 12) gridRef14x709 := runRef14x709

theorem grid : Lift.gate 177 14 12 frame split 29287
    (Carrier.stop 177 schedule gridRef14x709) = true := by decide +kernel

theorem entered : Lift.Entry rule 29287 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-19,26,32⟩ 176 12 29287
    (Carrier.stop 177 schedule gridRef14x709) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29287 ≤ 176 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29287 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 175 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 142, 143, 148, 149, 153, 155, 157, 158, 159, 160, 161, 163, 164, 165, 166, 168, 169, 170, 173, 175]

theorem transferred : RawEntry witness split 29287 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29287 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29287 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=29287) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29287+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=29287) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 176 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29287 frame ∧
      Highway (fun i => orbit v (29287+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=176) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x709
