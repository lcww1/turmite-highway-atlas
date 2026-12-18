import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder060 136 0xa00000000100000000100200000000100200000100200000000100200300000100000100000100000100200300400500000100200300400500600700800900a00b00000100200000100200300400000100000000100000100000000000000100200300400500000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1734
#last_grid gridOrder060 runOrder060

namespace Order060
def rule := Lift.literal 135 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 73, 74, 75, 76, 78, 80, 81, 83, 88, 91, 103, 109, 111, 113, 115, 119, 120, 123, 126, 127, 130, 131, 133, 134]
def split : Second.Split 9 := ⟨0,6,0,6,1,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xa00000000100000000100200000000100200000100200000000100200300000100000100000100000100200300400500000100200300400500600700800900a00b00000100200000100200300400000100000000100000100000000000000100200300400500000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 136 schedule :=
  Lift.checked (k:=135) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 73, 74, 75, 76, 78, 80, 81, 83, 88, 91, 103, 109, 111, 113, 115, 119, 120, 123, 126, 127, 130, 131, 133, 134]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=135) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 73, 74, 75, 76, 78, 80, 81, 83, 88, 91, 103, 109, 111, 113, 115, 119, 120, 123, 126, 127, 130, 131, 133, 134]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 136 schedule 1734 (start 11) gridOrder060 := runOrder060

theorem grid : Lift.gate 136 13 11 frame split 15397
    (Carrier.stop 136 schedule gridOrder060) = true := by decide +kernel

theorem entered : Lift.Entry rule 15397 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-19,25,25⟩ 135 11 15397
    (Carrier.stop 136 schedule gridOrder060) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15397 ≤ 135 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 15397 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 134 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 73, 74, 75, 76, 78, 80, 81, 83, 88, 91, 103, 109, 111, 113, 115, 119, 120, 123, 126, 127, 130, 131, 133, 134]

theorem transferred : RawEntry witness split 15397 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 15397 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 15397 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=15397) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (15397+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=15397) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 135 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15397 frame ∧
      Highway (fun i => orbit v (15397+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=135) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order060
