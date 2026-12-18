import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder025 151 0xa00000100000100000100200300400000000000000100000100000100200300400500000000100000100200300400000100200300400000000000100200300400500600700800000100200300400500600700800900a00b00c00000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 19 "" 16384 4530
#last_grid gridOrder025 runOrder025

namespace Order025
def rule := Lift.literal 150 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 112, 113, 114, 119, 124, 126, 127, 133, 135, 137, 138, 139, 140, 145, 147, 149]
def split : Second.Split 9 := ⟨0,2,5,6,5,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xa00000100000100000100200300400000000000000100000100000100200300400500000000100000100200300400000100200300400000000000100200300400500600700800000100200300400500600700800900a00b00c00000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 151 schedule :=
  Lift.checked (k:=150) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 112, 113, 114, 119, 124, 126, 127, 133, 135, 137, 138, 139, 140, 145, 147, 149]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=150) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 112, 113, 114, 119, 124, 126, 127, 133, 135, 137, 138, 139, 140, 145, 147, 149]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 151 schedule 4530 (start 19) gridOrder025 := runOrder025

theorem grid : Lift.gate 151 15 19 frame split 34045
    (Carrier.stop 151 schedule gridOrder025) = true := by decide +kernel

theorem entered : Lift.Entry rule 34045 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-19,34,33⟩ 150 19 34045
    (Carrier.stop 151 schedule gridOrder025) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34045 ≤ 150 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34045 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 149 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 112, 113, 114, 119, 124, 126, 127, 133, 135, 137, 138, 139, 140, 145, 147, 149]

theorem transferred : RawEntry witness split 34045 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34045 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34045 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=34045) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34045+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=34045) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 150 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34045 frame ∧
      Highway (fun i => orbit v (34045+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=150) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order025
