import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort178x086 207 0xa00b00c00d00e00f01001100000100200300400500600700800900a00000100200300400500600700800900a00b00000100000000100200000000100000100200300400000000100000100000100200000000100200300400000100000100200300400000000100200300000100000000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 28 "" 16384 11130
#last_grid gridShort178x086 runShort178x086

namespace Short178x086
def rule := Lift.literal 206 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 139, 140, 145, 147, 152, 153, 156, 158, 160, 161, 166, 168, 169, 172, 173, 175, 187, 198]
def split : Second.Split 9 := ⟨5,7,3,1,0,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,9),.north⟩
def schedule := 0xa00b00c00d00e00f01001100000100200300400500600700800900a00000100200300400500600700800900a00b00000100000000100200000000100000100200300400000000100000100000100200000000100200300400000100000100200300400000000100200300000100000000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 207 schedule :=
  Lift.checked (k:=206) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 139, 140, 145, 147, 152, 153, 156, 158, 160, 161, 166, 168, 169, 172, 173, 175, 187, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=206) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 139, 140, 145, 147, 152, 153, 156, 158, 160, 161, 166, 168, 169, 172, 173, 175, 187, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 207 schedule 11130 (start 28) gridShort178x086 := runShort178x086

theorem grid : Lift.gate 207 22 28 frame split 74959
    (Carrier.stop 207 schedule gridShort178x086) = true := by decide +kernel

theorem entered : Lift.Entry rule 74959 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-21,48,41⟩ 206 28 74959
    (Carrier.stop 207 schedule gridShort178x086) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 74959 ≤ 206 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 74959 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 177 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 139, 140, 145, 147, 152, 153, 156, 158, 160, 161, 166, 168, 169, 172, 173, 175]

theorem transferred : RawEntry witness split 74959 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 74959 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 74959 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=74959) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (74959+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=74959) transferred.1.lift transferred.2

theorem length : witness.turns.length = 178 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short178x086
