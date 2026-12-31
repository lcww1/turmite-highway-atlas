import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort165x176 213 0xa00b00c00d00e00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000000000000000000100000100000100000100000000000100000100000100000100200000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 26 "" 16384 9252
#last_grid gridShort165x176 runShort165x176

namespace Short165x176
def rule := Lift.literal 212 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 143, 145, 147, 149, 150, 151, 153, 155, 157, 159, 160, 161, 162, 163, 164, 174, 185, 196, 207]
def split : Second.Split 9 := ⟨2,1,6,4,6,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,5),.north⟩
def schedule := 0xa00b00c00d00e00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000000000000000000100000100000100000100000000000100000100000100000100200000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 143, 145, 147, 149, 150, 151, 153, 155, 157, 159, 160, 161, 162, 163, 164, 174, 185, 196, 207]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=212) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 143, 145, 147, 149, 150, 151, 153, 155, 157, 159, 160, 161, 162, 163, 164, 174, 185, 196, 207]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 9252 (start 26) gridShort165x176 := runShort165x176

theorem grid : Lift.gate 213 31 26 frame split 68603
    (Carrier.stop 213 schedule gridShort165x176) = true := by decide +kernel

theorem entered : Lift.Entry rule 68603 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-24,46,49⟩ 212 26 68603
    (Carrier.stop 213 schedule gridShort165x176) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 68603 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 68603 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 164 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 143, 145, 147, 149, 150, 151, 153, 155, 157, 159, 160, 161, 162, 163, 164]

theorem transferred : RawEntry witness split 68603 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 68603 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 68603 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=68603) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (68603+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=68603) transferred.1.lift transferred.2

theorem length : witness.turns.length = 165 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short165x176
