import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort169x086 182 0xa00b00c00000100200300400500600700800900000000100200300400500600700800900000100200300000000100200300400000100000100200300400000000100200300000100000000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 9210
#last_grid gridShort169x086 runShort169x086

namespace Short169x086
def rule := Lift.literal 181 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 139, 140, 145, 147, 152, 153, 157, 167, 168, 178]
def split : Second.Split 9 := ⟨5,7,3,1,0,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,9),.north⟩
def schedule := 0xa00b00c00000100200300400500600700800900000000100200300400500600700800900000100200300000000100200300400000100000100200300400000000100200300000100000000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 182 schedule :=
  Lift.checked (k:=181) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 139, 140, 145, 147, 152, 153, 157, 167, 168, 178]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=181) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 139, 140, 145, 147, 152, 153, 157, 167, 168, 178]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 182 schedule 9210 (start 21) gridShort169x086 := runShort169x086

theorem grid : Lift.gate 182 21 21 frame split 64771
    (Carrier.stop 182 schedule gridShort169x086) = true := by decide +kernel

theorem entered : Lift.Entry rule 64771 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-27,41,46⟩ 181 21 64771
    (Carrier.stop 182 schedule gridShort169x086) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 64771 ≤ 181 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 64771 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 139, 140, 145, 147, 152, 153, 157, 167, 168]

theorem transferred : RawEntry witness split 64771 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 64771 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 64771 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=64771) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (64771+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=64771) transferred.1.lift transferred.2

theorem length : witness.turns.length = 169 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short169x086
