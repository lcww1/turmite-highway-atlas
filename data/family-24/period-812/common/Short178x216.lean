import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort178x216 203 0xa00b00c00d00000100200300400500600700800900a00000100200300400500600700800900000000000000100200300400000100200300400000100000000100200300000000000100000100000100200000100200300000000000000000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 22 "" 16384 9920
#last_grid gridShort178x216 runShort178x216

namespace Short178x216
def rule := Lift.literal 202 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 153, 155, 156, 157, 161, 162, 164, 169, 174, 175, 176, 177, 187, 198]
def split : Second.Split 9 := ⟨2,5,6,4,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,5),.north⟩
def schedule := 0xa00b00c00d00000100200300400500600700800900a00000100200300400500600700800900000000000000100200300400000100200300400000100000000100200300000000000100000100000100200000100200300000000000000000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 203 schedule :=
  Lift.checked (k:=202) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 153, 155, 156, 157, 161, 162, 164, 169, 174, 175, 176, 177, 187, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=202) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 153, 155, 156, 157, 161, 162, 164, 169, 174, 175, 176, 177, 187, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 203 schedule 9920 (start 22) gridShort178x216 := runShort178x216

theorem grid : Lift.gate 203 27 22 frame split 80467
    (Carrier.stop 203 schedule gridShort178x216) = true := by decide +kernel

theorem entered : Lift.Entry rule 80467 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-36,43,57⟩ 202 22 80467
    (Carrier.stop 203 schedule gridShort178x216) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 80467 ≤ 202 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 80467 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 177 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 153, 155, 156, 157, 161, 162, 164, 169, 174, 175, 176, 177]

theorem transferred : RawEntry witness split 80467 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 80467 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 80467 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=80467) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (80467+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=80467) transferred.1.lift transferred.2

theorem length : witness.turns.length = 178 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short178x216
