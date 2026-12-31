import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort170x113 197 0xa00b00c00d00e00f00000100200300400500600700800900a00000100200300400500600700800900000100000100200300400500000000100000100200000000000100200000000000100200000100000000000000000000100000100200000100200000000000100000000000000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 7019
#last_grid gridShort170x113 runShort170x113

namespace Short170x113
def rule := Lift.literal 196 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 129, 130, 133, 136, 138, 139, 140, 141, 142, 143, 145, 148, 149, 150, 153, 154, 155, 158, 160, 161, 167, 169, 179, 190]
def split : Second.Split 9 := ⟨1,3,3,5,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,4),.north⟩
def schedule := 0xa00b00c00d00e00f00000100200300400500600700800900a00000100200300400500600700800900000100000100200300400500000000100000100200000000000100200000000000100200000100000000000000000000100000100200000100200000000000100000000000000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 197 schedule :=
  Lift.checked (k:=196) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 129, 130, 133, 136, 138, 139, 140, 141, 142, 143, 145, 148, 149, 150, 153, 154, 155, 158, 160, 161, 167, 169, 179, 190]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=196) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 129, 130, 133, 136, 138, 139, 140, 141, 142, 143, 145, 148, 149, 150, 153, 154, 155, 158, 160, 161, 167, 169, 179, 190]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 197 schedule 7019 (start 21) gridShort170x113 := runShort170x113

theorem grid : Lift.gate 197 27 21 frame split 55953
    (Carrier.stop 197 schedule gridShort170x113) = true := by decide +kernel

theorem entered : Lift.Entry rule 55953 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-22,43,42⟩ 196 21 55953
    (Carrier.stop 197 schedule gridShort170x113) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55953 ≤ 196 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55953 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 169 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 129, 130, 133, 136, 138, 139, 140, 141, 142, 143, 145, 148, 149, 150, 153, 154, 155, 158, 160, 161, 167, 169]

theorem transferred : RawEntry witness split 55953 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55953 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55953 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=55953) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55953+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=55953) transferred.1.lift transferred.2

theorem length : witness.turns.length = 170 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short170x113
