import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder058 99 0xa00000000100000100000000000100200300400500000000100200000000100000000100200300400500600700000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1479
#last_grid gridOrder058 runOrder058

namespace Order058
def rule := Lift.literal 98 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 83, 84, 90, 91, 92, 94, 96, 97]
def split : Second.Split 9 := ⟨0,5,8,6,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xa00000000100000100000000000100200300400500000000100200000000100000000100200300400500600700000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 99 schedule :=
  Lift.checked (k:=98) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 83, 84, 90, 91, 92, 94, 96, 97]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=98) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 83, 84, 90, 91, 92, 94, 96, 97]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 99 schedule 1479 (start 11) gridOrder058 := runOrder058

theorem grid : Lift.gate 99 13 11 frame split 15347
    (Carrier.stop 99 schedule gridOrder058) = true := by decide +kernel

theorem entered : Lift.Entry rule 15347 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-20,23,28⟩ 98 11 15347
    (Carrier.stop 99 schedule gridOrder058) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15347 ≤ 98 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 15347 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 97 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 83, 84, 90, 91, 92, 94, 96, 97]

theorem transferred : RawEntry witness split 15347 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 15347 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 15347 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=15347) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (15347+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=15347) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 98 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15347 frame ∧
      Highway (fun i => orbit v (15347+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=98) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order058
