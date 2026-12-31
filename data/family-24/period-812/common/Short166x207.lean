import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort166x207 237 0xa00b00c00000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000000100000100200300400500600700000100200300400500600700800000000100200300000100000000000000100200000100000100200000100200000000100000100200000000100200300400000000000100200300400500600000100200300400500600700800900000000100000000100200000000100000100000100000000100200000000100200000100200300000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 23 "" 16384 18273
#last_grid gridShort166x207 runShort166x207

namespace Short166x207
def rule := Lift.literal 236 [9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 110, 111, 112, 117, 118, 121, 123, 124, 127, 130, 132, 135, 136, 137, 138, 140, 144, 145, 154, 162, 164, 165, 175, 186, 197, 208, 219, 230, 232, 233]
def split : Second.Split 9 := ⟨4,3,2,2,4,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-15),.south⟩
def schedule := 0xa00b00c00000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000000100000100200300400500600700000100200300400500600700800000000100200300000100000000000000100200000100000100200000100200000000100000100200000000100200300400000000000100200300400500600000100200300400500600700800900000000100000000100200000000100000100000100000000100200000000100200000100200300000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 110, 111, 112, 117, 118, 121, 123, 124, 127, 130, 132, 135, 136, 137, 138, 140, 144, 145, 154, 162, 164, 165, 175, 186, 197, 208, 219, 230, 232, 233]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=236) (rs:=[9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 110, 111, 112, 117, 118, 121, 123, 124, 127, 130, 132, 135, 136, 137, 138, 140, 144, 145, 154, 162, 164, 165, 175, 186, 197, 208, 219, 230, 232, 233]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 18273 (start 23) gridShort166x207 := runShort166x207

theorem grid : Lift.gate 237 24 23 frame split 125283
    (Carrier.stop 237 schedule gridShort166x207) = true := by decide +kernel

theorem entered : Lift.Entry rule 125283 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-27,58,57⟩ 236 23 125283
    (Carrier.stop 237 schedule gridShort166x207) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 125283 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 125283 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 110, 111, 112, 117, 118, 121, 123, 124, 127, 130, 132, 135, 136, 137, 138, 140, 144, 145, 154, 162, 164, 165]

theorem transferred : RawEntry witness split 125283 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 125283 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 125283 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=125283) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (125283+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=125283) transferred.1.lift transferred.2

theorem length : witness.turns.length = 166 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short166x207
