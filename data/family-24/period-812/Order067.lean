import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder067 146 0xa00b00000100000000100200000100000100200000100000100200300400500000100200000100200300000000100200300000000000100200300400500600000100200300400500600700800900a00b00000000000100000000100200300000000100000000000000000100200000000100000000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 18 "" 16384 3852
#last_grid gridOrder067 runOrder067

namespace Order067
def rule := Lift.literal 145 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 110, 111, 112, 116, 117, 121, 124, 130, 132, 135, 137, 140, 141, 143]
def split : Second.Split 9 := ⟨0,6,7,6,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0xa00b00000100000000100200000100000100200000100000100200300400500000100200000100200300000000100200300000000000100200300400500600000100200300400500600700800900a00b00000000000100000000100200300000000100000000000000000100200000000100000000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 146 schedule :=
  Lift.checked (k:=145) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 110, 111, 112, 116, 117, 121, 124, 130, 132, 135, 137, 140, 141, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=145) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 110, 111, 112, 116, 117, 121, 124, 130, 132, 135, 137, 140, 141, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 146 schedule 3852 (start 18) gridOrder067 := runOrder067

theorem grid : Lift.gate 146 18 18 frame split 24317
    (Carrier.stop 146 schedule gridOrder067) = true := by decide +kernel

theorem entered : Lift.Entry rule 24317 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-18,30,29⟩ 145 18 24317
    (Carrier.stop 146 schedule gridOrder067) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24317 ≤ 145 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24317 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 143 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 110, 111, 112, 116, 117, 121, 124, 130, 132, 135, 137, 140, 141, 143]

theorem transferred : RawEntry witness split 24317 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24317 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24317 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24317) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24317+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24317) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 145 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24317 frame ∧
      Highway (fun i => orbit v (24317+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=145) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order067
