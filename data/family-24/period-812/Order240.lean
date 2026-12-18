import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder240 114 0xa00000100000000000100200300400500600000100200000100200000100000100000100000100000000000000100200300000000000000000100000000100200300400500600000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1465
#last_grid gridOrder240 runOrder240

namespace Order240
def rule := Lift.literal 113 [9, 20, 31, 42, 53, 63, 64, 66, 73, 74, 76, 77, 78, 79, 80, 84, 85, 86, 87, 89, 91, 93, 95, 98, 101, 108, 109, 110, 112]
def split : Second.Split 9 := ⟨3,7,9,3,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00000100000000000100200300400500600000100200000100200000100000100000100000100000000000000100200300000000000000000100000000100200300400500600000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 114 schedule :=
  Lift.checked (k:=113) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 73, 74, 76, 77, 78, 79, 80, 84, 85, 86, 87, 89, 91, 93, 95, 98, 101, 108, 109, 110, 112]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=113) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 73, 74, 76, 77, 78, 79, 80, 84, 85, 86, 87, 89, 91, 93, 95, 98, 101, 108, 109, 110, 112]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 114 schedule 1465 (start 11) gridOrder240 := runOrder240

theorem grid : Lift.gate 114 13 11 frame split 13831
    (Carrier.stop 114 schedule gridOrder240) = true := by decide +kernel

theorem entered : Lift.Entry rule 13831 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,26⟩ 113 11 13831
    (Carrier.stop 114 schedule gridOrder240) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13831 ≤ 113 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 13831 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 112 [9, 20, 31, 42, 53, 63, 64, 66, 73, 74, 76, 77, 78, 79, 80, 84, 85, 86, 87, 89, 91, 93, 95, 98, 101, 108, 109, 110, 112]

theorem transferred : RawEntry witness split 13831 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 13831 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 13831 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=13831) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (13831+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=13831) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 113 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13831 frame ∧
      Highway (fun i => orbit v (13831+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=113) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order240
