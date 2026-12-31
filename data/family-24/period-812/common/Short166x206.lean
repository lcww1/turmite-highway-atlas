import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort166x206 200 0xa00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100000100000100200300000000000100200300000000100000100200000100000100200300400500600000100000000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 23 "" 16384 15073
#last_grid gridShort166x206 runShort166x206

namespace Short166x206
def rule := Lift.literal 199 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 142, 144, 147, 149, 150, 154, 155, 156, 160, 162, 164, 175, 186, 197]
def split : Second.Split 9 := ⟨2,4,6,4,3,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,10),.north⟩
def schedule := 0xa00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100000100000100200300000000000100200300000000100000100200000100000100200300400500600000100000000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 200 schedule :=
  Lift.checked (k:=199) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 142, 144, 147, 149, 150, 154, 155, 156, 160, 162, 164, 175, 186, 197]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=199) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 142, 144, 147, 149, 150, 154, 155, 156, 160, 162, 164, 175, 186, 197]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 200 schedule 15073 (start 23) gridShort166x206 := runShort166x206

theorem grid : Lift.gate 200 24 23 frame split 95669
    (Carrier.stop 200 schedule gridShort166x206) = true := by decide +kernel

theorem entered : Lift.Entry rule 95669 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-28,44,51⟩ 199 23 95669
    (Carrier.stop 200 schedule gridShort166x206) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 95669 ≤ 199 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 95669 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 142, 144, 147, 149, 150, 154, 155, 156, 160, 162, 164]

theorem transferred : RawEntry witness split 95669 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 95669 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 95669 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=95669) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (95669+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=95669) transferred.1.lift transferred.2

theorem length : witness.turns.length = 166 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short166x206
