import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder020 112 0xa00000100200000100000100200000000000000000000100000100000000000100000100000100000000100200300400000000100000000100200000000100200300400500000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 1861
#last_grid gridOrder020 runOrder020

namespace Order020
def rule := Lift.literal 111 [9, 20, 31, 42, 53, 63, 64, 65, 71, 72, 75, 76, 78, 79, 84, 85, 87, 89, 91, 92, 93, 95, 97, 98, 99, 100, 101, 102, 105, 107, 110]
def split : Second.Split 9 := ⟨6,5,9,0,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00000100200000100000100200000000000000000000100000100000000000100000100000100000000100200300400000000100000000100200000000100200300400500000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 112 schedule :=
  Lift.checked (k:=111) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 71, 72, 75, 76, 78, 79, 84, 85, 87, 89, 91, 92, 93, 95, 97, 98, 99, 100, 101, 102, 105, 107, 110]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=111) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 71, 72, 75, 76, 78, 79, 84, 85, 87, 89, 91, 92, 93, 95, 97, 98, 99, 100, 101, 102, 105, 107, 110]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 112 schedule 1861 (start 12) gridOrder020 := runOrder020

theorem grid : Lift.gate 112 13 12 frame split 16463
    (Carrier.stop 112 schedule gridOrder020) = true := by decide +kernel

theorem entered : Lift.Entry rule 16463 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,25,26⟩ 111 12 16463
    (Carrier.stop 112 schedule gridOrder020) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16463 ≤ 111 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 16463 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 110 [9, 20, 31, 42, 53, 63, 64, 65, 71, 72, 75, 76, 78, 79, 84, 85, 87, 89, 91, 92, 93, 95, 97, 98, 99, 100, 101, 102, 105, 107, 110]

theorem transferred : RawEntry witness split 16463 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 16463 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 16463 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=16463) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (16463+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=16463) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 111 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16463 frame ∧
      Highway (fun i => orbit v (16463+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=111) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order020
