import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder269 115 0xa00b00c00d00e00000000000100000100000000100000000100200300400500600700800000100000100200300000100200300000100200300000100000100200300400500600700000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1419
#last_grid gridOrder269 runOrder269

namespace Order269
def rule := Lift.literal 114 [9, 20, 31, 42, 53, 63, 64, 66, 74, 76, 80, 84, 88, 90, 99, 100, 102, 103, 105, 107, 108, 109]
def split : Second.Split 9 := ⟨3,2,9,3,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00b00c00d00e00000000000100000100000000100000000100200300400500600700800000100000100200300000100200300000100200300000100000100200300400500600700000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 115 schedule :=
  Lift.checked (k:=114) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 74, 76, 80, 84, 88, 90, 99, 100, 102, 103, 105, 107, 108, 109]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=114) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 74, 76, 80, 84, 88, 90, 99, 100, 102, 103, 105, 107, 108, 109]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 115 schedule 1419 (start 11) gridOrder269 := runOrder269

theorem grid : Lift.gate 115 13 11 frame split 15107
    (Carrier.stop 115 schedule gridOrder269) = true := by decide +kernel

theorem entered : Lift.Entry rule 15107 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,27⟩ 114 11 15107
    (Carrier.stop 115 schedule gridOrder269) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15107 ≤ 114 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 15107 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 109 [9, 20, 31, 42, 53, 63, 64, 66, 74, 76, 80, 84, 88, 90, 99, 100, 102, 103, 105, 107, 108, 109]

theorem transferred : RawEntry witness split 15107 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 15107 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 15107 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=15107) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (15107+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=15107) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 114 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15107 frame ∧
      Highway (fun i => orbit v (15107+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=114) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order269
