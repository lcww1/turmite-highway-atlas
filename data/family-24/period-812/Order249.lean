import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder249 107 0xa00000000000100000000000000000100200300000100000100200300000100200000000100000000100200300000100000100000000000100000100000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 13 "" 16384 2463
#last_grid gridOrder249 runOrder249

namespace Order249
def rule := Lift.literal 106 [9, 20, 31, 42, 53, 63, 64, 66, 68, 70, 71, 72, 74, 76, 80, 81, 83, 84, 87, 91, 93, 97, 98, 99, 100, 101, 103, 104, 105]
def split : Second.Split 9 := ⟨3,0,9,3,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00000000000100000000000000000100200300000100000100200300000100200000000100000000100200300000100000100000000000100000100000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 107 schedule :=
  Lift.checked (k:=106) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 68, 70, 71, 72, 74, 76, 80, 81, 83, 84, 87, 91, 93, 97, 98, 99, 100, 101, 103, 104, 105]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=106) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 68, 70, 71, 72, 74, 76, 80, 81, 83, 84, 87, 91, 93, 97, 98, 99, 100, 101, 103, 104, 105]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 107 schedule 2463 (start 13) gridOrder249 := runOrder249

theorem grid : Lift.gate 107 14 13 frame split 19111
    (Carrier.stop 107 schedule gridOrder249) = true := by decide +kernel

theorem entered : Lift.Entry rule 19111 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-19,26,27⟩ 106 13 19111
    (Carrier.stop 107 schedule gridOrder249) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19111 ≤ 106 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 19111 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [9, 20, 31, 42, 53, 63, 64, 66, 68, 70, 71, 72, 74, 76, 80, 81, 83, 84, 87, 91, 93, 97, 98, 99, 100, 101, 103, 104, 105]

theorem transferred : RawEntry witness split 19111 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 19111 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 19111 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=19111) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (19111+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=19111) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 106 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19111 frame ∧
      Highway (fun i => orbit v (19111+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=106) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order249
