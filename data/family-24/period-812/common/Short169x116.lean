import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort169x116 214 0xa00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00000100200000000100200300400500600700800000100000100200300400000100000100200000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 37 "" 16384 14833
#last_grid gridShort169x116 runShort169x116

namespace Short169x116
def rule := Lift.literal 213 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 162, 163, 166, 178, 189, 200, 211]
def split : Second.Split 9 := ⟨5,4,3,1,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,22),.north⟩
def schedule := 0xa00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00000100200000000100200300400500600700800000100000100200300400000100000100200000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 162, 163, 166, 178, 189, 200, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=213) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 162, 163, 166, 178, 189, 200, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 14833 (start 37) gridShort169x116 := runShort169x116

theorem grid : Lift.gate 214 30 37 frame split 104281
    (Carrier.stop 214 schedule gridShort169x116) = true := by decide +kernel

theorem entered : Lift.Entry rule 104281 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-33,-24,48,65⟩ 213 37 104281
    (Carrier.stop 214 schedule gridShort169x116) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 104281 ≤ 213 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 104281 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 162, 163, 166]

theorem transferred : RawEntry witness split 104281 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 104281 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 104281 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=104281) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (104281+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=104281) transferred.1.lift transferred.2

theorem length : witness.turns.length = 169 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short169x116
