import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort166x133 185 0xa00b00c00d00e00f01001101200000100200300400500600700800900000100200000000000100200300400500600700800900a00000100200300400500000100200300000000100200000000000100000000000000100200000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 31 "" 16384 9480
#last_grid gridShort166x133 runShort166x133

namespace Short166x133
def rule := Lift.literal 184 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 128, 129, 130, 131, 133, 134, 135, 138, 139, 143, 149, 160, 161, 162, 165, 175]
def split : Second.Split 9 := ⟨1,5,3,5,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,9),.north⟩
def schedule := 0xa00b00c00d00e00f01001101200000100200300400500600700800900000100200000000000100200300400500600700800900a00000100200300400500000100200300000000100200000000000100000000000000100200000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 185 schedule :=
  Lift.checked (k:=184) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 128, 129, 130, 131, 133, 134, 135, 138, 139, 143, 149, 160, 161, 162, 165, 175]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=184) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 128, 129, 130, 131, 133, 134, 135, 138, 139, 143, 149, 160, 161, 162, 165, 175]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 185 schedule 9480 (start 31) gridShort166x133 := runShort166x133

theorem grid : Lift.gate 185 27 31 frame split 72015
    (Carrier.stop 185 schedule gridShort166x133) = true := by decide +kernel

theorem entered : Lift.Entry rule 72015 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-24,52,49⟩ 184 31 72015
    (Carrier.stop 185 schedule gridShort166x133) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 72015 ≤ 184 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 72015 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 128, 129, 130, 131, 133, 134, 135, 138, 139, 143, 149, 160, 161, 162, 165]

theorem transferred : RawEntry witness split 72015 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 72015 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 72015 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=72015) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (72015+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=72015) transferred.1.lift transferred.2

theorem length : witness.turns.length = 166 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short166x133
