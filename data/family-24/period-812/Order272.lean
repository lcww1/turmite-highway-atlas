import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder272 111 0xa00b00000000100200000100200000000000100000000000100000100000100200300000100000100000100200300400500600700000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 13 "" 16384 2203
#last_grid gridOrder272 runOrder272

namespace Order272
def rule := Lift.literal 110 [9, 20, 31, 42, 53, 64, 65, 66, 68, 74, 75, 83, 85, 87, 91, 93, 95, 96, 97, 99, 100, 101, 104, 107, 108]
def split : Second.Split 9 := ⟨3,3,2,3,4,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xa00b00000000100200000100200000000000100000000000100000100000100200300000100000100000100200300400500600700000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 111 schedule :=
  Lift.checked (k:=110) (rs:=[9, 20, 31, 42, 53, 64, 65, 66, 68, 74, 75, 83, 85, 87, 91, 93, 95, 96, 97, 99, 100, 101, 104, 107, 108]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=110) (rs:=[9, 20, 31, 42, 53, 64, 65, 66, 68, 74, 75, 83, 85, 87, 91, 93, 95, 96, 97, 99, 100, 101, 104, 107, 108]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 111 schedule 2203 (start 13) gridOrder272 := runOrder272

theorem grid : Lift.gate 111 17 13 frame split 24235
    (Carrier.stop 111 schedule gridOrder272) = true := by decide +kernel

theorem entered : Lift.Entry rule 24235 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-16,36,33⟩ 110 13 24235
    (Carrier.stop 111 schedule gridOrder272) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24235 ≤ 110 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24235 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 108 [9, 20, 31, 42, 53, 64, 65, 66, 68, 74, 75, 83, 85, 87, 91, 93, 95, 96, 97, 99, 100, 101, 104, 107, 108]

theorem transferred : RawEntry witness split 24235 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24235 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24235 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24235) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24235+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24235) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 110 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24235 frame ∧
      Highway (fun i => orbit v (24235+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=110) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order272
