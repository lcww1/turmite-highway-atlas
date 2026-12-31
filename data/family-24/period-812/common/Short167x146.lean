import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort167x146 198 0xa00b00c00d00e00f01001101201300000100200300400500600700800900a00000100200300400500600700800900000000100000100000000100000000100200300000100000100200300400000100000100200000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 34 "" 16384 11233
#last_grid gridShort167x146 runShort167x146

namespace Short167x146
def rule := Lift.literal 197 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 157, 158, 160, 161, 163, 165, 166, 176, 187]
def split : Second.Split 9 := ⟨5,1,3,1,6,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,22),.north⟩
def schedule := 0xa00b00c00d00e00f01001101201300000100200300400500600700800900a00000100200300400500600700800900000000100000100000000100000000100200300000100000100200300400000100000100200000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 198 schedule :=
  Lift.checked (k:=197) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 157, 158, 160, 161, 163, 165, 166, 176, 187]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=197) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 157, 158, 160, 161, 163, 165, 166, 176, 187]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 198 schedule 11233 (start 34) gridShort167x146 := runShort167x146

theorem grid : Lift.gate 198 13 34 frame split 82157
    (Carrier.stop 198 schedule gridShort167x146) = true := by decide +kernel

theorem entered : Lift.Entry rule 82157 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-30,-17,57,41⟩ 197 34 82157
    (Carrier.stop 198 schedule gridShort167x146) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 82157 ≤ 197 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 82157 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 166 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 157, 158, 160, 161, 163, 165, 166]

theorem transferred : RawEntry witness split 82157 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 82157 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 82157 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=82157) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (82157+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=82157) transferred.1.lift transferred.2

theorem length : witness.turns.length = 167 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short167x146
