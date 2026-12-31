import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort178x206 203 0xa00b00c00d00000100200300400500600700800900a00000100200300400500600700800900000100000000100200000100000100000100000000100200300000100000100200300400000000000100200300000100000100000000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 43 "" 16384 11957
#last_grid gridShort178x206 runShort178x206

namespace Short178x206
def rule := Lift.literal 202 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 152, 153, 158, 160, 164, 165, 167, 169, 171, 174, 175, 177, 187, 198]
def split : Second.Split 9 := ⟨4,3,3,2,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,22),.north⟩
def schedule := 0xa00b00c00d00000100200300400500600700800900a00000100200300400500600700800900000100000000100200000100000100000100000000100200300000100000100200300400000000000100200300000100000100000000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 203 schedule :=
  Lift.checked (k:=202) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 152, 153, 158, 160, 164, 165, 167, 169, 171, 174, 175, 177, 187, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=202) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 152, 153, 158, 160, 164, 165, 167, 169, 171, 174, 175, 177, 187, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 203 schedule 11957 (start 43) gridShort178x206 := runShort178x206

theorem grid : Lift.gate 203 15 43 frame split 82125
    (Carrier.stop 203 schedule gridShort178x206) = true := by decide +kernel

theorem entered : Lift.Entry rule 82125 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-39,-17,52,43⟩ 202 43 82125
    (Carrier.stop 203 schedule gridShort178x206) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 82125 ≤ 202 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 82125 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 177 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 152, 153, 158, 160, 164, 165, 167, 169, 171, 174, 175, 177]

theorem transferred : RawEntry witness split 82125 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 82125 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 82125 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=82125) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (82125+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=82125) transferred.1.lift transferred.2

theorem length : witness.turns.length = 178 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short178x206
