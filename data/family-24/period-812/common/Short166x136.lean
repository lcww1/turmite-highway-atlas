import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort166x136 218 0xa00b00c00d00e00f01001101200000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100000000100000100200300000100000100200300400000100000100200000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 33 "" 16384 9828
#last_grid gridShort166x136 runShort166x136

namespace Short166x136
def rule := Lift.literal 217 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 157, 159, 160, 162, 175, 186, 197, 208]
def split : Second.Split 9 := ⟨1,5,6,5,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(10,23),.north⟩
def schedule := 0xa00b00c00d00e00f01001101200000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100000000100000100200300000100000100200300400000100000100200000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 218 schedule :=
  Lift.checked (k:=217) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 157, 159, 160, 162, 175, 186, 197, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=217) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 157, 159, 160, 162, 175, 186, 197, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 218 schedule 9828 (start 33) gridShort166x136 := runShort166x136

theorem grid : Lift.gate 218 22 33 frame split 74783
    (Carrier.stop 218 schedule gridShort166x136) = true := by decide +kernel

theorem entered : Lift.Entry rule 74783 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-29,-15,45,49⟩ 217 33 74783
    (Carrier.stop 218 schedule gridShort166x136) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 74783 ≤ 217 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 74783 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 157, 159, 160, 162]

theorem transferred : RawEntry witness split 74783 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 74783 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 74783 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=74783) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (74783+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=74783) transferred.1.lift transferred.2

theorem length : witness.turns.length = 166 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short166x136
