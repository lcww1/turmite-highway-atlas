import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder069 114 0xa00000000000100000000100200300000100200000000100200300400500000100000100000100000000100200000100000100200000100000100000100200300400500600000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1489
#last_grid gridOrder069 runOrder069

namespace Order069
def rule := Lift.literal 113 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 74, 76, 78, 81, 83, 86, 87, 89, 91, 93, 99, 100, 103, 107, 108, 110, 111, 112]
def split : Second.Split 9 := ⟨0,6,9,6,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xa00000000000100000000100200300000100200000000100200300400500000100000100000100000000100200000100000100200000100000100000100200300400500600000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 114 schedule :=
  Lift.checked (k:=113) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 74, 76, 78, 81, 83, 86, 87, 89, 91, 93, 99, 100, 103, 107, 108, 110, 111, 112]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=113) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 74, 76, 78, 81, 83, 86, 87, 89, 91, 93, 99, 100, 103, 107, 108, 110, 111, 112]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 114 schedule 1489 (start 11) gridOrder069 := runOrder069

theorem grid : Lift.gate 114 13 11 frame split 14383
    (Carrier.stop 114 schedule gridOrder069) = true := by decide +kernel

theorem entered : Lift.Entry rule 14383 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-20,25,26⟩ 113 11 14383
    (Carrier.stop 114 schedule gridOrder069) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14383 ≤ 113 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14383 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 112 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 74, 76, 78, 81, 83, 86, 87, 89, 91, 93, 99, 100, 103, 107, 108, 110, 111, 112]

theorem transferred : RawEntry witness split 14383 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14383 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14383 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=14383) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14383+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=14383) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 113 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14383 frame ∧
      Highway (fun i => orbit v (14383+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=113) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order069
