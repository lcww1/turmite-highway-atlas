import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort178x226 217 0xa00b00c00d00e00f01000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00c00000000100200300400500600000100000000000000000100000100000100200000100000100200300400000100000100200000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 29 "" 16384 8000
#last_grid gridShort178x226 runShort178x226

namespace Short178x226
def rule := Lift.literal 216 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 158, 160, 161, 162, 163, 164, 166, 173, 174, 187, 198, 209]
def split : Second.Split 9 := ⟨2,6,6,4,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(10,23),.north⟩
def schedule := 0xa00b00c00d00e00f01000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00c00000000100200300400500600000100000000000000000100000100000100200000100000100200300400000100000100200000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 217 schedule :=
  Lift.checked (k:=216) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 158, 160, 161, 162, 163, 164, 166, 173, 174, 187, 198, 209]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=216) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 158, 160, 161, 162, 163, 164, 166, 173, 174, 187, 198, 209]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 217 schedule 8000 (start 29) gridShort178x226 := runShort178x226

theorem grid : Lift.gate 217 13 29 frame split 58435
    (Carrier.stop 217 schedule gridShort178x226) = true := by decide +kernel

theorem entered : Lift.Entry rule 58435 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-15,40,40⟩ 216 29 58435
    (Carrier.stop 217 schedule gridShort178x226) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 58435 ≤ 216 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 58435 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 177 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 158, 160, 161, 162, 163, 164, 166, 173, 174]

theorem transferred : RawEntry witness split 58435 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 58435 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 58435 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=58435) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (58435+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=58435) transferred.1.lift transferred.2

theorem length : witness.turns.length = 178 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short178x226
