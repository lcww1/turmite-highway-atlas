import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder108 141 0xa00b00c00d00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200000000000100000100000100000100000000000000100000100200300400500000100000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 24 "" 16384 6752
#last_grid gridOrder108 runOrder108

namespace Order108
def rule := Lift.literal 140 [9, 20, 31, 42, 53, 63, 65, 71, 73, 74, 75, 76, 78, 80, 82, 84, 85, 86, 89, 91, 93, 103, 114, 125, 136]
def split : Second.Split 9 := ⟨5,5,1,1,2,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-12),.south⟩
def schedule := 0xa00b00c00d00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200000000000100000100000100000100000000000000100000100200300400500000100000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 141 schedule :=
  Lift.checked (k:=140) (rs:=[9, 20, 31, 42, 53, 63, 65, 71, 73, 74, 75, 76, 78, 80, 82, 84, 85, 86, 89, 91, 93, 103, 114, 125, 136]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=140) (rs:=[9, 20, 31, 42, 53, 63, 65, 71, 73, 74, 75, 76, 78, 80, 82, 84, 85, 86, 89, 91, 93, 103, 114, 125, 136]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 141 schedule 6752 (start 24) gridOrder108 := runOrder108

theorem grid : Lift.gate 141 15 24 frame split 49957
    (Carrier.stop 141 schedule gridOrder108) = true := by decide +kernel

theorem entered : Lift.Entry rule 49957 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-15,41,39⟩ 140 24 49957
    (Carrier.stop 141 schedule gridOrder108) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 49957 ≤ 140 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 49957 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 63, 65, 71, 73, 74, 75, 76, 78, 80, 82, 84, 85, 86, 89, 91, 93]

theorem transferred : RawEntry witness split 49957 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 49957 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 49957 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=49957) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (49957+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=49957) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 140 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 49957 frame ∧
      Highway (fun i => orbit v (49957+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=140) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order108
