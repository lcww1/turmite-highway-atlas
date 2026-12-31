import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort177x206 205 0xa00b00c00d00e00f01000000100200300400500600700800900a00000100200300400500600700800900000000000000000100000000100000100000000100000000000000100000100200000100200000100200000100200300000000000000000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 27 "" 16384 10262
#last_grid gridShort177x206 runShort177x206

namespace Short177x206
def rule := Lift.literal 204 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 154, 157, 159, 160, 161, 162, 164, 165, 167, 169, 170, 172, 173, 174, 175, 176, 186, 197]
def split : Second.Split 9 := ⟨2,4,6,4,3,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,5),.north⟩
def schedule := 0xa00b00c00d00e00f01000000100200300400500600700800900a00000100200300400500600700800900000000000000000100000000100000100000000100000000000000100000100200000100200000100200000100200300000000000000000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 205 schedule :=
  Lift.checked (k:=204) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 154, 157, 159, 160, 161, 162, 164, 165, 167, 169, 170, 172, 173, 174, 175, 176, 186, 197]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=204) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 154, 157, 159, 160, 161, 162, 164, 165, 167, 169, 170, 172, 173, 174, 175, 176, 186, 197]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 205 schedule 10262 (start 27) gridShort177x206 := runShort177x206

theorem grid : Lift.gate 205 29 27 frame split 81159
    (Carrier.stop 205 schedule gridShort177x206) = true := by decide +kernel

theorem entered : Lift.Entry rule 81159 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-34,50,57⟩ 204 27 81159
    (Carrier.stop 205 schedule gridShort177x206) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 81159 ≤ 204 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 81159 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 176 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 154, 157, 159, 160, 161, 162, 164, 165, 167, 169, 170, 172, 173, 174, 175, 176]

theorem transferred : RawEntry witness split 81159 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 81159 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 81159 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=81159) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (81159+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=81159) transferred.1.lift transferred.2

theorem length : witness.turns.length = 177 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short177x206
