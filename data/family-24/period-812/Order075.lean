import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder075 115 0xa00000000100000000000100200000000000000100200300000100200000000100200300000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 15 "" 16384 2270
#last_grid gridOrder075 runOrder075

namespace Order075
def rule := Lift.literal 114 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 94, 95, 98, 102, 103, 104, 105, 108, 109, 110, 112, 113]
def split : Second.Split 9 := ⟨0,7,5,6,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xa00000000100000000000100200000000000000100200300000100200000000100200300000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 115 schedule :=
  Lift.checked (k:=114) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 94, 95, 98, 102, 103, 104, 105, 108, 109, 110, 112, 113]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=114) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 94, 95, 98, 102, 103, 104, 105, 108, 109, 110, 112, 113]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 115 schedule 2270 (start 15) gridOrder075 := runOrder075

theorem grid : Lift.gate 115 13 15 frame split 18697
    (Carrier.stop 115 schedule gridOrder075) = true := by decide +kernel

theorem entered : Lift.Entry rule 18697 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-17,25,29⟩ 114 15 18697
    (Carrier.stop 115 schedule gridOrder075) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18697 ≤ 114 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18697 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 113 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 94, 95, 98, 102, 103, 104, 105, 108, 109, 110, 112, 113]

theorem transferred : RawEntry witness split 18697 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18697 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18697 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=18697) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18697+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=18697) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 114 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18697 frame ∧
      Highway (fun i => orbit v (18697+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=114) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order075
