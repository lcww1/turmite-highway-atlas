import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder160 108 0xa00b00000000100200300000000100000000000000000100200300000100000100000100200000100000000100000000000100200300000000100200300000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1435
#last_grid gridOrder160 runOrder160

namespace Order160
def rule := Lift.literal 107 [9, 20, 31, 42, 53, 63, 64, 66, 70, 71, 75, 76, 77, 79, 80, 82, 85, 87, 89, 93, 94, 95, 96, 97, 99, 100, 104, 105]
def split : Second.Split 9 := ⟨4,7,9,2,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00b00000000100200300000000100000000000000000100200300000100000100000100200000100000000100000000000100200300000000100200300000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 108 schedule :=
  Lift.checked (k:=107) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 70, 71, 75, 76, 77, 79, 80, 82, 85, 87, 89, 93, 94, 95, 96, 97, 99, 100, 104, 105]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=107) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 70, 71, 75, 76, 77, 79, 80, 82, 85, 87, 89, 93, 94, 95, 96, 97, 99, 100, 104, 105]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 108 schedule 1435 (start 11) gridOrder160 := runOrder160

theorem grid : Lift.gate 108 13 11 frame split 14451
    (Carrier.stop 108 schedule gridOrder160) = true := by decide +kernel

theorem entered : Lift.Entry rule 14451 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,26⟩ 107 11 14451
    (Carrier.stop 108 schedule gridOrder160) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14451 ≤ 107 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14451 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [9, 20, 31, 42, 53, 63, 64, 66, 70, 71, 75, 76, 77, 79, 80, 82, 85, 87, 89, 93, 94, 95, 96, 97, 99, 100, 104, 105]

theorem transferred : RawEntry witness split 14451 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14451 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14451 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=14451) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14451+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=14451) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 107 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14451 frame ∧
      Highway (fun i => orbit v (14451+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=107) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order160
