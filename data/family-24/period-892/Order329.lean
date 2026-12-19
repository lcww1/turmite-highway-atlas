import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder329 110 0xb00000100200300400500600700800000000000100000100200300400000000100000000000000000000000000100200300400500600700000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1211
#last_grid gridOrder329 runOrder329

namespace Order329
def rule := Lift.literal 109 [10, 22, 34, 46, 58, 69, 70, 72, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 95, 97, 98, 99, 108]
def split : Second.Split 10 := ⟨3,2,10,4,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00000100200300400500600700800000000000100000100200300400000000100000000000000000000000000100200300400500600700000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 110 schedule :=
  Lift.checked (k:=109) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 95, 97, 98, 99, 108]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=109) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 95, 97, 98, 99, 108]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 110 schedule 1211 (start 11) gridOrder329 := runOrder329

theorem grid : Lift.gate 110 13 11 frame split 13479
    (Carrier.stop 110 schedule gridOrder329) = true := by decide +kernel

theorem entered : Lift.Entry rule 13479 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,24⟩ 109 11 13479
    (Carrier.stop 110 schedule gridOrder329) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13479 ≤ 109 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 13479 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 108 [10, 22, 34, 46, 58, 69, 70, 72, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 95, 97, 98, 99, 108]

theorem transferred : RawEntry witness split 13479 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 13479 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 13479 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=13479) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (13479+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=13479) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 109 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13479 frame ∧
      Highway (fun i => orbit v (13479+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=109) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order329
