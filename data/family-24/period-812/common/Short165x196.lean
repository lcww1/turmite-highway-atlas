import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort165x196 180 0xa00b00c00d00e00000100200300400500600700800900a00b00000100200300400500600700800900000000000000100000100000100000100200000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 22 "" 16384 5441
#last_grid gridShort165x196 runShort165x196

namespace Short165x196
def rule := Lift.literal 179 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 143, 145, 147, 149, 150, 151, 152, 162, 174]
def split : Second.Split 9 := ⟨4,4,3,2,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,4),.north⟩
def schedule := 0xa00b00c00d00e00000100200300400500600700800900a00b00000100200300400500600700800900000000000000100000100000100000100200000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 143, 145, 147, 149, 150, 151, 152, 162, 174]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=179) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 143, 145, 147, 149, 150, 151, 152, 162, 174]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 5441 (start 22) gridShort165x196 := runShort165x196

theorem grid : Lift.gate 180 28 22 frame split 45621
    (Carrier.stop 180 schedule gridShort165x196) = true := by decide +kernel

theorem entered : Lift.Entry rule 45621 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-17,41,38⟩ 179 22 45621
    (Carrier.stop 180 schedule gridShort165x196) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45621 ≤ 179 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45621 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 164 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 143, 145, 147, 149, 150, 151, 152, 162]

theorem transferred : RawEntry witness split 45621 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45621 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45621 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=45621) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45621+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=45621) transferred.1.lift transferred.2

theorem length : witness.turns.length = 165 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short165x196
