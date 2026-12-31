import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort165x135 175 0xa00b00c00d00e00f01001101201301401500000100200300400500600000100200300400000000100200000100200000100200000000000100200300400500600700800000100000100000000100000000100200000000100000100000000100000100200000000000000100200300000100200300400500600000100000000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 20 "" 16384 9709
#last_grid gridShort165x135 runShort165x135

namespace Short165x135
def rule := Lift.literal 174 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 93, 100, 104, 105, 106, 107, 110, 112, 113, 115, 117, 118, 121, 122, 124, 125, 127, 129, 138, 139, 140, 143, 146, 149, 150, 155, 162]
def split : Second.Split 9 := ⟨5,2,4,1,5,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xa00b00c00d00e00f01001101201301401500000100200300400500600000100200300400000000100200000100200000100200000000000100200300400500600700800000100000100000000100000000100200000000100000100000000100000100200000000000000100200300000100200300400500600000100000000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 175 schedule :=
  Lift.checked (k:=174) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 93, 100, 104, 105, 106, 107, 110, 112, 113, 115, 117, 118, 121, 122, 124, 125, 127, 129, 138, 139, 140, 143, 146, 149, 150, 155, 162]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=174) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 93, 100, 104, 105, 106, 107, 110, 112, 113, 115, 117, 118, 121, 122, 124, 125, 127, 129, 138, 139, 140, 143, 146, 149, 150, 155, 162]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 175 schedule 9709 (start 20) gridShort165x135 := runShort165x135

theorem grid : Lift.gate 175 25 20 frame split 72743
    (Carrier.stop 175 schedule gridShort165x135) = true := by decide +kernel

theorem entered : Lift.Entry rule 72743 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-30,46,56⟩ 174 20 72743
    (Carrier.stop 175 schedule gridShort165x135) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 72743 ≤ 174 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 72743 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 164 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 93, 100, 104, 105, 106, 107, 110, 112, 113, 115, 117, 118, 121, 122, 124, 125, 127, 129, 138, 139, 140, 143, 146, 149, 150, 155, 162]

theorem transferred : RawEntry witness split 72743 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 72743 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 72743 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=72743) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (72743+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=72743) transferred.1.lift transferred.2

theorem length : witness.turns.length = 165 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short165x135
