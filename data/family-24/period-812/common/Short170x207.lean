import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort170x207 222 0xa00b00c00d00e00f01001101200000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100200300400500600700800900a00000000100000100200300400500600700000000100200300000100000000000000100200000100000100200000100200000000100000100200000000100200300400000000000100200300400500600000100200300400500600700800900000000100000000100200000000100000100000100000000100200000000100200000100200300000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 23 "" 16384 17115
#last_grid gridShort170x207 runShort170x207

namespace Short170x207
def rule := Lift.literal 221 [9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 110, 111, 112, 117, 118, 121, 123, 124, 127, 130, 132, 135, 136, 137, 138, 140, 144, 145, 153, 155, 156, 167, 169, 179, 190, 201, 212]
def split : Second.Split 9 := ⟨4,3,2,2,4,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-15),.south⟩
def schedule := 0xa00b00c00d00e00f01001101200000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100200300400500600700800900a00000000100000100200300400500600700000000100200300000100000000000000100200000100000100200000100200000000100000100200000000100200300400000000000100200300400500600000100200300400500600700800900000000100000000100200000000100000100000100000000100200000000100200000100200300000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 222 schedule :=
  Lift.checked (k:=221) (rs:=[9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 110, 111, 112, 117, 118, 121, 123, 124, 127, 130, 132, 135, 136, 137, 138, 140, 144, 145, 153, 155, 156, 167, 169, 179, 190, 201, 212]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=221) (rs:=[9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 110, 111, 112, 117, 118, 121, 123, 124, 127, 130, 132, 135, 136, 137, 138, 140, 144, 145, 153, 155, 156, 167, 169, 179, 190, 201, 212]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 222 schedule 17115 (start 23) gridShort170x207 := runShort170x207

theorem grid : Lift.gate 222 14 23 frame split 105011
    (Carrier.stop 222 schedule gridShort170x207) = true := by decide +kernel

theorem entered : Lift.Entry rule 105011 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-17,46,50⟩ 221 23 105011
    (Carrier.stop 222 schedule gridShort170x207) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 105011 ≤ 221 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 105011 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 169 [9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 110, 111, 112, 117, 118, 121, 123, 124, 127, 130, 132, 135, 136, 137, 138, 140, 144, 145, 153, 155, 156, 167, 169]

theorem transferred : RawEntry witness split 105011 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 105011 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 105011 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=105011) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (105011+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=105011) transferred.1.lift transferred.2

theorem length : witness.turns.length = 170 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short170x207
