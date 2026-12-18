import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder090 101 0xa00b00c00d00e00f01001101201301401501600000000000000100200300400000100200000100200300000000100200300000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1243
#last_grid gridOrder090 runOrder090

namespace Order090
def rule := Lift.literal 100 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 71, 72, 76, 79, 84, 85, 86, 87]
def split : Second.Split 9 := ⟨5,6,9,1,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00b00c00d00e00f01001101201301401501600000000000000100200300400000100200000100200300000000100200300000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 101 schedule :=
  Lift.checked (k:=100) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 71, 72, 76, 79, 84, 85, 86, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=100) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 71, 72, 76, 79, 84, 85, 86, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 101 schedule 1243 (start 11) gridOrder090 := runOrder090

theorem grid : Lift.gate 101 13 11 frame split 12391
    (Carrier.stop 101 schedule gridOrder090) = true := by decide +kernel

theorem entered : Lift.Entry rule 12391 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,24⟩ 100 11 12391
    (Carrier.stop 101 schedule gridOrder090) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 12391 ≤ 100 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 12391 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 90 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 71, 72, 76, 79, 84, 85, 86, 87]

theorem transferred : RawEntry witness split 12391 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 12391 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 12391 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=12391) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (12391+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=12391) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 100 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 12391 frame ∧
      Highway (fun i => orbit v (12391+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=100) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order090
