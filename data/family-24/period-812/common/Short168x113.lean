import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort168x113 185 0xa00b00c00d00e00f01000000100200300400500600700800900a00000100200300400000000100000000100000000000100200000000000100200000100000000000000000000100000100200000100200000000000100000000000000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 25 "" 16384 7599
#last_grid gridShort168x113 runShort168x113

namespace Short168x113
def rule := Lift.literal 184 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 129, 130, 133, 136, 138, 139, 140, 141, 142, 143, 145, 148, 149, 150, 153, 154, 155, 157, 158, 160, 161, 166, 177]
def split : Second.Split 9 := ⟨1,3,3,5,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,4),.north⟩
def schedule := 0xa00b00c00d00e00f01000000100200300400500600700800900a00000100200300400000000100000000100000000000100200000000000100200000100000000000000000000100000100200000100200000000000100000000000000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 185 schedule :=
  Lift.checked (k:=184) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 129, 130, 133, 136, 138, 139, 140, 141, 142, 143, 145, 148, 149, 150, 153, 154, 155, 157, 158, 160, 161, 166, 177]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=184) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 129, 130, 133, 136, 138, 139, 140, 141, 142, 143, 145, 148, 149, 150, 153, 154, 155, 157, 158, 160, 161, 166, 177]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 185 schedule 7599 (start 25) gridShort168x113 := runShort168x113

theorem grid : Lift.gate 185 28 25 frame split 59009
    (Carrier.stop 185 schedule gridShort168x113) = true := by decide +kernel

theorem entered : Lift.Entry rule 59009 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-22,47,43⟩ 184 25 59009
    (Carrier.stop 185 schedule gridShort168x113) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 59009 ≤ 184 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 59009 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 167 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 129, 130, 133, 136, 138, 139, 140, 141, 142, 143, 145, 148, 149, 150, 153, 154, 155, 157, 158, 160, 161, 166]

theorem transferred : RawEntry witness split 59009 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 59009 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 59009 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=59009) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (59009+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=59009) transferred.1.lift transferred.2

theorem length : witness.turns.length = 168 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short168x113
