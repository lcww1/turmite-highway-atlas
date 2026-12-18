import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder064 113 0xa00000100000000000100200300000000100200300000100000100000100000100200300400500600000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 2684
#last_grid gridOrder064 runOrder064

namespace Order064
def rule := Lift.literal 112 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 92, 94, 96, 98, 102, 103, 107, 108, 109, 111]
def split : Second.Split 9 := ⟨6,1,5,0,6,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xa00000100000000000100200300000000100200300000100000100000100000100200300400500600000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 113 schedule :=
  Lift.checked (k:=112) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 92, 94, 96, 98, 102, 103, 107, 108, 109, 111]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=112) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 92, 94, 96, 98, 102, 103, 107, 108, 109, 111]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 113 schedule 2684 (start 12) gridOrder064 := runOrder064

theorem grid : Lift.gate 113 13 12 frame split 23469
    (Carrier.stop 113 schedule gridOrder064) = true := by decide +kernel

theorem entered : Lift.Entry rule 23469 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,24,35⟩ 112 12 23469
    (Carrier.stop 113 schedule gridOrder064) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23469 ≤ 112 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23469 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 111 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 92, 94, 96, 98, 102, 103, 107, 108, 109, 111]

theorem transferred : RawEntry witness split 23469 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23469 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23469 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=23469) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23469+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=23469) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 112 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23469 frame ∧
      Highway (fun i => orbit v (23469+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=112) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order064
