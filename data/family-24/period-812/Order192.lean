import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder192 110 0xa00000100000100000000100200000000100200300400500600000100200000000100000000100200300400500000000000100000100000000100000000100000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 17 "" 16384 1931
#last_grid gridOrder192 runOrder192

namespace Order192
def rule := Lift.literal 109 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 69, 70, 72, 73, 75, 77, 78, 79, 85, 86, 88, 89, 92, 99, 100, 103, 104, 106, 108]
def split : Second.Split 9 := ⟨2,3,2,4,4,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xa00000100000100000000100200000000100200300400500600000100200000000100000000100200300400500000000000100000100000000100000000100000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 110 schedule :=
  Lift.checked (k:=109) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 69, 70, 72, 73, 75, 77, 78, 79, 85, 86, 88, 89, 92, 99, 100, 103, 104, 106, 108]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=109) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 69, 70, 72, 73, 75, 77, 78, 79, 85, 86, 88, 89, 92, 99, 100, 103, 104, 106, 108]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 110 schedule 1931 (start 17) gridOrder192 := runOrder192

theorem grid : Lift.gate 110 16 17 frame split 16603
    (Carrier.stop 110 schedule gridOrder192) = true := by decide +kernel

theorem entered : Lift.Entry rule 16603 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-15,27,26⟩ 109 17 16603
    (Carrier.stop 110 schedule gridOrder192) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16603 ≤ 109 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 16603 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 108 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 69, 70, 72, 73, 75, 77, 78, 79, 85, 86, 88, 89, 92, 99, 100, 103, 104, 106, 108]

theorem transferred : RawEntry witness split 16603 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 16603 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 16603 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=16603) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (16603+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=16603) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 109 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16603 frame ∧
      Highway (fun i => orbit v (16603+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=109) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order192
