import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort166x226 219 0xa00b00c00d00e00f01001101201300000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00c00d00000000100200000100000100200000000100000100200000000000000100000000100200000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 23 "" 16384 12487
#last_grid gridShort166x226 runShort166x226

namespace Short166x226
def rule := Lift.literal 218 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 136, 137, 140, 141, 143, 144, 145, 146, 149, 151, 152, 155, 157, 160, 161, 175, 186, 197, 208]
def split : Second.Split 9 := ⟨2,6,6,4,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,10),.north⟩
def schedule := 0xa00b00c00d00e00f01001101201300000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00c00d00000000100200000100000100200000000100000100200000000000000100000000100200000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 219 schedule :=
  Lift.checked (k:=218) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 136, 137, 140, 141, 143, 144, 145, 146, 149, 151, 152, 155, 157, 160, 161, 175, 186, 197, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=218) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 136, 137, 140, 141, 143, 144, 145, 146, 149, 151, 152, 155, 157, 160, 161, 175, 186, 197, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 219 schedule 12487 (start 23) gridShort166x226 := runShort166x226

theorem grid : Lift.gate 219 24 23 frame split 79865
    (Carrier.stop 219 schedule gridShort166x226) = true := by decide +kernel

theorem entered : Lift.Entry rule 79865 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-24,44,47⟩ 218 23 79865
    (Carrier.stop 219 schedule gridShort166x226) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 79865 ≤ 218 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 79865 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 136, 137, 140, 141, 143, 144, 145, 146, 149, 151, 152, 155, 157, 160, 161]

theorem transferred : RawEntry witness split 79865 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 79865 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 79865 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=79865) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (79865+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=79865) transferred.1.lift transferred.2

theorem length : witness.turns.length = 166 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short166x226
