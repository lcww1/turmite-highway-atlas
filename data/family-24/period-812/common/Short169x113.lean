import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort169x113 188 0xa00b00c00d00e00f01001101200000100200300400500600700800900000100200300400500600700000000000000100000000000100200000000000100200000100000000000000000000100000100200000100200000000000100000000000000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 25 "" 16384 7647
#last_grid gridShort169x113 runShort169x113

namespace Short169x113
def rule := Lift.literal 187 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 129, 130, 133, 136, 138, 139, 140, 141, 142, 143, 145, 148, 149, 150, 153, 154, 155, 157, 158, 159, 160, 168, 178]
def split : Second.Split 9 := ⟨1,3,3,5,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,4),.north⟩
def schedule := 0xa00b00c00d00e00f01001101200000100200300400500600700800900000100200300400500600700000000000000100000000000100200000000000100200000100000000000000000000100000100200000100200000000000100000000000000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 188 schedule :=
  Lift.checked (k:=187) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 129, 130, 133, 136, 138, 139, 140, 141, 142, 143, 145, 148, 149, 150, 153, 154, 155, 157, 158, 159, 160, 168, 178]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=187) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 129, 130, 133, 136, 138, 139, 140, 141, 142, 143, 145, 148, 149, 150, 153, 154, 155, 157, 158, 159, 160, 168, 178]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 188 schedule 7647 (start 25) gridShort169x113 := runShort169x113

theorem grid : Lift.gate 188 28 25 frame split 59177
    (Carrier.stop 188 schedule gridShort169x113) = true := by decide +kernel

theorem entered : Lift.Entry rule 59177 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-22,47,43⟩ 187 25 59177
    (Carrier.stop 188 schedule gridShort169x113) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 59177 ≤ 187 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 59177 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 129, 130, 133, 136, 138, 139, 140, 141, 142, 143, 145, 148, 149, 150, 153, 154, 155, 157, 158, 159, 160, 168]

theorem transferred : RawEntry witness split 59177 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 59177 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 59177 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=59177) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (59177+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=59177) transferred.1.lift transferred.2

theorem length : witness.turns.length = 169 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short169x113
