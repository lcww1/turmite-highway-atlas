import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort168x176 190 0xa00000100200300400500600700800900a00000100200300400500600700800900a00b00000100000000000000100200300400000100200000000000000100000100000100000100200000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 22 "" 16384 8826
#last_grid gridShort168x176 runShort168x176

namespace Short168x176
def rule := Lift.literal 189 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 143, 145, 147, 149, 150, 151, 152, 155, 160, 161, 162, 163, 165, 177, 188]
def split : Second.Split 9 := ⟨2,1,6,4,6,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,5),.north⟩
def schedule := 0xa00000100200300400500600700800900a00000100200300400500600700800900a00b00000100000000000000100200300400000100200000000000000100000100000100000100200000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 143, 145, 147, 149, 150, 151, 152, 155, 160, 161, 162, 163, 165, 177, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=189) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 143, 145, 147, 149, 150, 151, 152, 155, 160, 161, 162, 163, 165, 177, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 8826 (start 22) gridShort168x176 := runShort168x176

theorem grid : Lift.gate 190 27 22 frame split 72259
    (Carrier.stop 190 schedule gridShort168x176) = true := by decide +kernel

theorem entered : Lift.Entry rule 72259 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-37,42,58⟩ 189 22 72259
    (Carrier.stop 190 schedule gridShort168x176) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 72259 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 72259 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 167 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 143, 145, 147, 149, 150, 151, 152, 155, 160, 161, 162, 163, 165]

theorem transferred : RawEntry witness split 72259 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 72259 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 72259 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=72259) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (72259+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=72259) transferred.1.lift transferred.2

theorem length : witness.turns.length = 168 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short168x176
