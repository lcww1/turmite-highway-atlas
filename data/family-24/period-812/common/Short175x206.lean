import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort175x206 211 0xa00b00c00d00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100000000100200000100200000000000100200000100000000000000100000000000000100000100000100000100200000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 28 "" 16384 9888
#last_grid gridShort175x206 runShort175x206

namespace Short175x206
def rule := Lift.literal 210 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 143, 145, 147, 149, 150, 151, 152, 154, 155, 156, 157, 159, 162, 163, 164, 167, 170, 171, 173, 184, 195, 206]
def split : Second.Split 9 := ⟨2,4,6,4,3,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,5),.north⟩
def schedule := 0xa00b00c00d00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100000000100200000100200000000000100200000100000000000000100000000000000100000100000100000100200000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 211 schedule :=
  Lift.checked (k:=210) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 143, 145, 147, 149, 150, 151, 152, 154, 155, 156, 157, 159, 162, 163, 164, 167, 170, 171, 173, 184, 195, 206]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=210) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 143, 145, 147, 149, 150, 151, 152, 154, 155, 156, 157, 159, 162, 163, 164, 167, 170, 171, 173, 184, 195, 206]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 211 schedule 9888 (start 28) gridShort175x206 := runShort175x206

theorem grid : Lift.gate 211 28 28 frame split 73827
    (Carrier.stop 211 schedule gridShort175x206) = true := by decide +kernel

theorem entered : Lift.Entry rule 73827 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-31,48,53⟩ 210 28 73827
    (Carrier.stop 211 schedule gridShort175x206) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 73827 ≤ 210 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 73827 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 174 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 143, 145, 147, 149, 150, 151, 152, 154, 155, 156, 157, 159, 162, 163, 164, 167, 170, 171, 173]

theorem transferred : RawEntry witness split 73827 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 73827 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 73827 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=73827) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (73827+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=73827) transferred.1.lift transferred.2

theorem length : witness.turns.length = 175 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short175x206
