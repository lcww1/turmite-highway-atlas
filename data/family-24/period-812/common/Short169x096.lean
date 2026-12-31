import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort169x096 185 0xa00b00c00d00e00f00000100200300400500600700800900000100200000000000100000100200000000000100200000100000100200300400000100000100200000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 30 "" 16384 7763
#last_grid gridShort169x096 runShort169x096

namespace Short169x096
def rule := Lift.literal 184 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 157, 158, 161, 163, 164, 165, 168, 178]
def split : Second.Split 9 := ⟨5,6,3,1,1,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,22),.north⟩
def schedule := 0xa00b00c00d00e00f00000100200300400500600700800900000100200000000000100000100200000000000100200000100000100200300400000100000100200000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 185 schedule :=
  Lift.checked (k:=184) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 157, 158, 161, 163, 164, 165, 168, 178]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=184) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 157, 158, 161, 163, 164, 165, 168, 178]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 185 schedule 7763 (start 30) gridShort169x096 := runShort169x096

theorem grid : Lift.gate 185 18 30 frame split 59061
    (Carrier.stop 185 schedule gridShort169x096) = true := by decide +kernel

theorem entered : Lift.Entry rule 59061 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-15,42,44⟩ 184 30 59061
    (Carrier.stop 185 schedule gridShort169x096) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 59061 ≤ 184 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 59061 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 157, 158, 161, 163, 164, 165, 168]

theorem transferred : RawEntry witness split 59061 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 59061 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 59061 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=59061) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (59061+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=59061) transferred.1.lift transferred.2

theorem length : witness.turns.length = 169 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short169x096
