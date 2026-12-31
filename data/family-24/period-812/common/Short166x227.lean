import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort166x227 188 0xa00000100200300400500600700800900a00000100200300400500600700800900a00000000000000000000000000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000100000000000000000100200000000100000100200000100200300400000100200300400000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 15 "" 16384 6487
#last_grid gridShort166x227 runShort166x227

namespace Short166x227
def rule := Lift.literal 187 [9, 20, 31, 42, 53, 63, 68, 73, 76, 78, 79, 82, 83, 84, 85, 86, 88, 89, 91, 92, 103, 114, 125, 136, 147, 152, 154, 157, 158, 159, 160, 161, 162, 163, 164, 175, 186]
def split : Second.Split 9 := ⟨4,1,2,2,6,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xa00000100200300400500600700800900a00000100200300400500600700800900a00000000000000000000000000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000100000000000000000100200000000100000100200000100200300400000100200300400000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 188 schedule :=
  Lift.checked (k:=187) (rs:=[9, 20, 31, 42, 53, 63, 68, 73, 76, 78, 79, 82, 83, 84, 85, 86, 88, 89, 91, 92, 103, 114, 125, 136, 147, 152, 154, 157, 158, 159, 160, 161, 162, 163, 164, 175, 186]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=187) (rs:=[9, 20, 31, 42, 53, 63, 68, 73, 76, 78, 79, 82, 83, 84, 85, 86, 88, 89, 91, 92, 103, 114, 125, 136, 147, 152, 154, 157, 158, 159, 160, 161, 162, 163, 164, 175, 186]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 188 schedule 6487 (start 15) gridShort166x227 := runShort166x227

theorem grid : Lift.gate 188 15 15 frame split 47979
    (Carrier.stop 188 schedule gridShort166x227) = true := by decide +kernel

theorem entered : Lift.Entry rule 47979 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-16,30,40⟩ 187 15 47979
    (Carrier.stop 188 schedule gridShort166x227) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 47979 ≤ 187 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 47979 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [9, 20, 31, 42, 53, 63, 68, 73, 76, 78, 79, 82, 83, 84, 85, 86, 88, 89, 91, 92, 103, 114, 125, 136, 147, 152, 154, 157, 158, 159, 160, 161, 162, 163, 164]

theorem transferred : RawEntry witness split 47979 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 47979 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 47979 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=47979) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (47979+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=47979) transferred.1.lift transferred.2

theorem length : witness.turns.length = 166 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short166x227
