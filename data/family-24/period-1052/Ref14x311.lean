import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x311 180 0xd00000000000000100200300400000100200300000000000000100200000000000100000000100200000100200300400000100200300400500000000100000000000000000100200300000100200300400500000100200000000000000100200000100200300000000000000100000100200000100200000000000000000100000100000000100200000100000100200000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 3233
#last_grid gridRef14x311 runRef14x311

namespace Ref14x311
def rule := Lift.literal 179 [12, 26, 40, 54, 68, 81, 82, 83, 86, 88, 91, 92, 94, 96, 97, 98, 99, 100, 103, 106, 108, 109, 110, 111, 115, 118, 119, 120, 121, 124, 130, 134, 135, 136, 137, 138, 140, 141, 147, 152, 155, 156, 158, 159, 160, 163, 164, 165, 166, 170, 175, 176, 177, 178]
def split : Second.Split 12 := ⟨2,1,12,7,9,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00000000000000100200300400000100200300000000000000100200000000000100000000100200000100200300400000100200300400500000000100000000000000000100200300000100200300400500000100200000000000000100200000100200300000000000000100000100200000100200000000000000000100000100000000100200000100000100200000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 86, 88, 91, 92, 94, 96, 97, 98, 99, 100, 103, 106, 108, 109, 110, 111, 115, 118, 119, 120, 121, 124, 130, 134, 135, 136, 137, 138, 140, 141, 147, 152, 155, 156, 158, 159, 160, 163, 164, 165, 166, 170, 175, 176, 177, 178]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=179) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 86, 88, 91, 92, 94, 96, 97, 98, 99, 100, 103, 106, 108, 109, 110, 111, 115, 118, 119, 120, 121, 124, 130, 134, 135, 136, 137, 138, 140, 141, 147, 152, 155, 156, 158, 159, 160, 163, 164, 165, 166, 170, 175, 176, 177, 178]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 3233 (start 11) gridRef14x311 := runRef14x311

theorem grid : Lift.gate 180 13 11 frame split 32083
    (Carrier.stop 180 schedule gridRef14x311) = true := by decide +kernel

theorem entered : Lift.Entry rule 32083 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,28,33⟩ 179 11 32083
    (Carrier.stop 180 schedule gridRef14x311) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32083 ≤ 179 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32083 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 178 [12, 26, 40, 54, 68, 81, 82, 83, 86, 88, 91, 92, 94, 96, 97, 98, 99, 100, 103, 106, 108, 109, 110, 111, 115, 118, 119, 120, 121, 124, 130, 134, 135, 136, 137, 138, 140, 141, 147, 152, 155, 156, 158, 159, 160, 163, 164, 165, 166, 170, 175, 176, 177, 178]

theorem transferred : RawEntry witness split 32083 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32083 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32083 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=32083) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32083+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=32083) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 179 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32083 frame ∧
      Highway (fun i => orbit v (32083+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=179) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x311
