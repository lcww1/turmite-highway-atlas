import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder081 119 0xa00000000000100200300000000100200300000000100200300000000100200300400500600700000000000000000000000000100000100000000000100000100000100200300000000100200000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 1968
#last_grid gridOrder081 runOrder081

namespace Order081
def rule := Lift.literal 118 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 70, 71, 75, 77, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 100, 101, 105, 106, 110, 111, 115, 116, 117]
def split : Second.Split 9 := ⟨1,0,1,5,7,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xa00000000000100200300000000100200300000000100200300000000100200300400500600700000000000000000000000000100000100000000000100000100000100200300000000100200000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 119 schedule :=
  Lift.checked (k:=118) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 70, 71, 75, 77, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 100, 101, 105, 106, 110, 111, 115, 116, 117]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=118) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 70, 71, 75, 77, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 100, 101, 105, 106, 110, 111, 115, 116, 117]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 119 schedule 1968 (start 12) gridOrder081 := runOrder081

theorem grid : Lift.gate 119 13 12 frame split 16693
    (Carrier.stop 119 schedule gridOrder081) = true := by decide +kernel

theorem entered : Lift.Entry rule 16693 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-21,26,29⟩ 118 12 16693
    (Carrier.stop 119 schedule gridOrder081) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16693 ≤ 118 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 16693 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 117 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 70, 71, 75, 77, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 100, 101, 105, 106, 110, 111, 115, 116, 117]

theorem transferred : RawEntry witness split 16693 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 16693 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 16693 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=16693) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (16693+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=16693) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 118 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16693 frame ∧
      Highway (fun i => orbit v (16693+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=118) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order081
