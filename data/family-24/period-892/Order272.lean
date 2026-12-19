import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder272 114 0xb00c00d00000100200300400500600700800900a00b00000100200000100200000000100000000100200300000000100200300000000100200000100200300400000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 15 "" 16384 1241
#last_grid gridOrder272 runOrder272

namespace Order272
def rule := Lift.literal 113 [10, 22, 34, 46, 58, 69, 70, 75, 78, 79, 83, 84, 88, 89, 91, 92, 95, 98, 110]
def split : Second.Split 10 := ⟨5,2,2,2,6,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xb00c00d00000100200300400500600700800900a00b00000100200000100200000000100000000100200300000000100200300000000100200000100200300400000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 114 schedule :=
  Lift.checked (k:=113) (rs:=[10, 22, 34, 46, 58, 69, 70, 75, 78, 79, 83, 84, 88, 89, 91, 92, 95, 98, 110]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=113) (rs:=[10, 22, 34, 46, 58, 69, 70, 75, 78, 79, 83, 84, 88, 89, 91, 92, 95, 98, 110]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 114 schedule 1241 (start 15) gridOrder272 := runOrder272

theorem grid : Lift.gate 114 13 15 frame split 14515
    (Carrier.stop 114 schedule gridOrder272) = true := by decide +kernel

theorem entered : Lift.Entry rule 14515 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-12,23,25⟩ 113 15 14515
    (Carrier.stop 114 schedule gridOrder272) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14515 ≤ 113 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14515 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 75, 78, 79, 83, 84, 88, 89, 91, 92, 95, 98]

theorem transferred : RawEntry witness split 14515 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14515 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14515 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=14515) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14515+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=14515) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 113 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14515 frame ∧
      Highway (fun i => orbit v (14515+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=113) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order272
