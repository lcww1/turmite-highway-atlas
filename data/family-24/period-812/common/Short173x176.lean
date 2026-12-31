import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort173x176 215 0xa00b00c00d00e00f01001101201300000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100200300400500000000000000000100200000100000000000100000100000100200000100200300000000000000000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 22 "" 16384 11902
#last_grid gridShort173x176 runShort173x176

namespace Short173x176
def rule := Lift.literal 214 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 153, 155, 156, 157, 159, 162, 163, 164, 165, 166, 172, 182, 193, 204]
def split : Second.Split 9 := ⟨2,1,6,4,6,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,5),.north⟩
def schedule := 0xa00b00c00d00e00f01001101201300000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100200300400500000000000000000100200000100000000000100000100000100200000100200300000000000000000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 153, 155, 156, 157, 159, 162, 163, 164, 165, 166, 172, 182, 193, 204]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=214) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 153, 155, 156, 157, 159, 162, 163, 164, 165, 166, 172, 182, 193, 204]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 11902 (start 22) gridShort173x176 := runShort173x176

theorem grid : Lift.gate 215 27 22 frame split 87903
    (Carrier.stop 215 schedule gridShort173x176) = true := by decide +kernel

theorem entered : Lift.Entry rule 87903 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-37,42,58⟩ 214 22 87903
    (Carrier.stop 215 schedule gridShort173x176) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 87903 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 87903 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 172 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 153, 155, 156, 157, 159, 162, 163, 164, 165, 166, 172]

theorem transferred : RawEntry witness split 87903 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 87903 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 87903 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=87903) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (87903+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=87903) transferred.1.lift transferred.2

theorem length : witness.turns.length = 173 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short173x176
