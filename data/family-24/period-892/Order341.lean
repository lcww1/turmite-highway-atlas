import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder341 110 0xb00000100200000100000000100200000100200000000100000100200000000100000000100200300000000100200300400000000100200300000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 18 "" 16384 2333
#last_grid gridOrder341 runOrder341

namespace Order341
def rule := Lift.literal 109 [10, 22, 34, 46, 58, 69, 71, 75, 76, 81, 82, 86, 87, 89, 90, 93, 95, 96, 99, 102, 103, 105, 108]
def split : Second.Split 10 := ⟨3,4,0,4,4,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xb00000100200000100000000100200000100200000000100000100200000000100000000100200300000000100200300400000000100200300000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 110 schedule :=
  Lift.checked (k:=109) (rs:=[10, 22, 34, 46, 58, 69, 71, 75, 76, 81, 82, 86, 87, 89, 90, 93, 95, 96, 99, 102, 103, 105, 108]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=109) (rs:=[10, 22, 34, 46, 58, 69, 71, 75, 76, 81, 82, 86, 87, 89, 90, 93, 95, 96, 99, 102, 103, 105, 108]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 110 schedule 2333 (start 18) gridOrder341 := runOrder341

theorem grid : Lift.gate 110 13 18 frame split 26047
    (Carrier.stop 110 schedule gridOrder341) = true := by decide +kernel

theorem entered : Lift.Entry rule 26047 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-12,30,32⟩ 109 18 26047
    (Carrier.stop 110 schedule gridOrder341) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26047 ≤ 109 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26047 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 108 [10, 22, 34, 46, 58, 69, 71, 75, 76, 81, 82, 86, 87, 89, 90, 93, 95, 96, 99, 102, 103, 105, 108]

theorem transferred : RawEntry witness split 26047 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26047 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26047 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=26047) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26047+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=26047) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 109 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26047 frame ∧
      Highway (fun i => orbit v (26047+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=109) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order341
