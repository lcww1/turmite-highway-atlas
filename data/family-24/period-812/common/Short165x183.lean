import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort165x183 180 0xa00b00c00d00e00000100200300400500600700800900a00000100000100200000100200000100200300000100200000000000000100000100000000100200000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 24 "" 16384 9813
#last_grid gridShort165x183 runShort165x183

namespace Short165x183
def rule := Lift.literal 179 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 136, 137, 140, 141, 143, 145, 146, 147, 148, 151, 155, 158, 161, 163, 174]
def split : Second.Split 9 := ⟨4,5,6,2,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,12),.north⟩
def schedule := 0xa00b00c00d00e00000100200300400500600700800900a00000100000100200000100200000100200300000100200000000000000100000100000000100200000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 136, 137, 140, 141, 143, 145, 146, 147, 148, 151, 155, 158, 161, 163, 174]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=179) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 136, 137, 140, 141, 143, 145, 146, 147, 148, 151, 155, 158, 161, 163, 174]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 9813 (start 24) gridShort165x183 := runShort165x183

theorem grid : Lift.gate 180 23 24 frame split 67213
    (Carrier.stop 180 schedule gridShort165x183) = true := by decide +kernel

theorem entered : Lift.Entry rule 67213 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-22,47,46⟩ 179 24 67213
    (Carrier.stop 180 schedule gridShort165x183) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67213 ≤ 179 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67213 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 164 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 136, 137, 140, 141, 143, 145, 146, 147, 148, 151, 155, 158, 161, 163]

theorem transferred : RawEntry witness split 67213 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67213 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67213 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=67213) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67213+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=67213) transferred.1.lift transferred.2

theorem length : witness.turns.length = 165 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short165x183
