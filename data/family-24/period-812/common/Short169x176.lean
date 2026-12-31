import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort169x176 188 0xa00b00c00d00e00f01001101200000100200300400500600700800900000100200000000000000000000100000100200000100200000000100200000100200300000000000000000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 23 "" 16384 8280
#last_grid gridShort169x176 runShort169x176

namespace Short169x176
def rule := Lift.literal 187 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 152, 155, 158, 160, 161, 162, 163, 164, 165, 168, 178]
def split : Second.Split 9 := ⟨2,1,6,4,6,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,5),.north⟩
def schedule := 0xa00b00c00d00e00f01001101200000100200300400500600700800900000100200000000000000000000100000100200000100200000000100200000100200300000000000000000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 188 schedule :=
  Lift.checked (k:=187) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 152, 155, 158, 160, 161, 162, 163, 164, 165, 168, 178]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=187) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 152, 155, 158, 160, 161, 162, 163, 164, 165, 168, 178]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 188 schedule 8280 (start 23) gridShort169x176 := runShort169x176

theorem grid : Lift.gate 188 27 23 frame split 64767
    (Carrier.stop 188 schedule gridShort169x176) = true := by decide +kernel

theorem entered : Lift.Entry rule 64767 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-27,43,48⟩ 187 23 64767
    (Carrier.stop 188 schedule gridShort169x176) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 64767 ≤ 187 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 64767 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 152, 155, 158, 160, 161, 162, 163, 164, 165, 168]

theorem transferred : RawEntry witness split 64767 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 64767 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 64767 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=64767) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (64767+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=64767) transferred.1.lift transferred.2

theorem length : witness.turns.length = 169 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short169x176
