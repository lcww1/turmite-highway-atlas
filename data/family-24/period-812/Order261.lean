import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder261 136 0xa00000100200000100200000000100000100200000100200300400000100000100000100000000100000000100200000000000100200000000000000000000100000100200000100200000100000100200300000000100000000100200300400500600700000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 3113
#last_grid gridOrder261 runOrder261

namespace Order261
def rule := Lift.literal 135 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 84, 86, 89, 92, 94, 95, 96, 97, 98, 99, 102, 103, 104, 107, 108, 110, 111, 113, 115, 117, 122, 125, 127, 128, 131, 134]
def split : Second.Split 9 := ⟨3,5,8,3,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00000100200000100200000000100000100200000100200300400000100000100000100000000100000000100200000000000100200000000000000000000100000100200000100200000100000100200300000000100000000100200300400500600700000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 136 schedule :=
  Lift.checked (k:=135) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 84, 86, 89, 92, 94, 95, 96, 97, 98, 99, 102, 103, 104, 107, 108, 110, 111, 113, 115, 117, 122, 125, 127, 128, 131, 134]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=135) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 84, 86, 89, 92, 94, 95, 96, 97, 98, 99, 102, 103, 104, 107, 108, 110, 111, 113, 115, 117, 122, 125, 127, 128, 131, 134]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 136 schedule 3113 (start 11) gridOrder261 := runOrder261

theorem grid : Lift.gate 136 14 11 frame split 21643
    (Carrier.stop 136 schedule gridOrder261) = true := by decide +kernel

theorem entered : Lift.Entry rule 21643 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-19,26,31⟩ 135 11 21643
    (Carrier.stop 136 schedule gridOrder261) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21643 ≤ 135 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21643 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 134 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 84, 86, 89, 92, 94, 95, 96, 97, 98, 99, 102, 103, 104, 107, 108, 110, 111, 113, 115, 117, 122, 125, 127, 128, 131, 134]

theorem transferred : RawEntry witness split 21643 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21643 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21643 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=21643) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21643+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=21643) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 135 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21643 frame ∧
      Highway (fun i => orbit v (21643+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=135) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order261
