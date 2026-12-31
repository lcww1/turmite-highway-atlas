import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort169x207 177 0xa00b00c00d00e00f01001100000000000100200300400500600700800900000000100000100200300400500600700000000100200300000100000000000000100200000100000100200000100200000000100000100200000000100200300400000000000100200300400500600000100200300400500600700800900000000100000000100200000000100000100000100000000100200000000100200000100200300000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 23 "" 16384 12833
#last_grid gridShort169x207 runShort169x207

namespace Short169x207
def rule := Lift.literal 176 [9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 110, 111, 112, 117, 118, 121, 123, 124, 127, 130, 132, 135, 136, 137, 138, 140, 144, 145, 153, 155, 156, 166, 167, 168]
def split : Second.Split 9 := ⟨4,3,2,2,4,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-15),.south⟩
def schedule := 0xa00b00c00d00e00f01001100000000000100200300400500600700800900000000100000100200300400500600700000000100200300000100000000000000100200000100000100200000100200000000100000100200000000100200300400000000000100200300400500600000100200300400500600700800900000000100000000100200000000100000100000100000000100200000000100200000100200300000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 177 schedule :=
  Lift.checked (k:=176) (rs:=[9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 110, 111, 112, 117, 118, 121, 123, 124, 127, 130, 132, 135, 136, 137, 138, 140, 144, 145, 153, 155, 156, 166, 167, 168]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=176) (rs:=[9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 110, 111, 112, 117, 118, 121, 123, 124, 127, 130, 132, 135, 136, 137, 138, 140, 144, 145, 153, 155, 156, 166, 167, 168]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 177 schedule 12833 (start 23) gridShort169x207 := runShort169x207

theorem grid : Lift.gate 177 14 23 frame split 83255
    (Carrier.stop 177 schedule gridShort169x207) = true := by decide +kernel

theorem entered : Lift.Entry rule 83255 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-17,46,51⟩ 176 23 83255
    (Carrier.stop 177 schedule gridShort169x207) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 83255 ≤ 176 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 83255 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 110, 111, 112, 117, 118, 121, 123, 124, 127, 130, 132, 135, 136, 137, 138, 140, 144, 145, 153, 155, 156, 166, 167, 168]

theorem transferred : RawEntry witness split 83255 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 83255 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 83255 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=83255) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (83255+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=83255) transferred.1.lift transferred.2

theorem length : witness.turns.length = 169 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short169x207
