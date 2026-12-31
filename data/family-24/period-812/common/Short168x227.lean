import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort168x227 190 0xa00000100200300400500600700800900a00000100200300400500600700800900a00000100200000100200300000000000100200000100200000000100200000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000100000000000000000100200000000100000100200000100200300400000100200300400000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 19 "" 16384 6505
#last_grid gridShort168x227 runShort168x227

namespace Short168x227
def rule := Lift.literal 189 [9, 20, 31, 42, 53, 63, 68, 73, 76, 78, 79, 82, 83, 84, 85, 86, 88, 89, 91, 92, 103, 114, 125, 136, 147, 150, 151, 154, 157, 158, 159, 163, 166, 177, 188]
def split : Second.Split 9 := ⟨4,1,2,2,6,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xa00000100200300400500600700800900a00000100200300400500600700800900a00000100200000100200300000000000100200000100200000000100200000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000100000000000000000100200000000100000100200000100200300400000100200300400000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[9, 20, 31, 42, 53, 63, 68, 73, 76, 78, 79, 82, 83, 84, 85, 86, 88, 89, 91, 92, 103, 114, 125, 136, 147, 150, 151, 154, 157, 158, 159, 163, 166, 177, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=189) (rs:=[9, 20, 31, 42, 53, 63, 68, 73, 76, 78, 79, 82, 83, 84, 85, 86, 88, 89, 91, 92, 103, 114, 125, 136, 147, 150, 151, 154, 157, 158, 159, 163, 166, 177, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 6505 (start 19) gridShort168x227 := runShort168x227

theorem grid : Lift.gate 190 13 19 frame split 50439
    (Carrier.stop 190 schedule gridShort168x227) = true := by decide +kernel

theorem entered : Lift.Entry rule 50439 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-14,33,38⟩ 189 19 50439
    (Carrier.stop 190 schedule gridShort168x227) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50439 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50439 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 167 [9, 20, 31, 42, 53, 63, 68, 73, 76, 78, 79, 82, 83, 84, 85, 86, 88, 89, 91, 92, 103, 114, 125, 136, 147, 150, 151, 154, 157, 158, 159, 163, 166]

theorem transferred : RawEntry witness split 50439 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50439 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50439 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=50439) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50439+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=50439) transferred.1.lift transferred.2

theorem length : witness.turns.length = 168 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short168x227
