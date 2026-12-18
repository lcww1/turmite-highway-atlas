import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder247 118 0xa00b00c00d00e00f01001101201301401501601700000100200300400500600700800900000000100200000100200000000000000100000000100000000100200000000100000100000000000100200300000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 4932
#last_grid gridOrder247 runOrder247

namespace Order247
def rule := Lift.literal 117 [9, 20, 31, 42, 53, 63, 67, 68, 69, 71, 73, 74, 77, 78, 80, 81, 83, 84, 85, 86, 89, 92, 93, 103]
def split : Second.Split 9 := ⟨3,7,2,3,0,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,20),.west⟩
def schedule := 0xa00b00c00d00e00f01001101201301401501601700000100200300400500600700800900000000100200000100200000000000000100000000100000000100200000000100000100000000000100200300000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 118 schedule :=
  Lift.checked (k:=117) (rs:=[9, 20, 31, 42, 53, 63, 67, 68, 69, 71, 73, 74, 77, 78, 80, 81, 83, 84, 85, 86, 89, 92, 93, 103]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=117) (rs:=[9, 20, 31, 42, 53, 63, 67, 68, 69, 71, 73, 74, 77, 78, 80, 81, 83, 84, 85, 86, 89, 92, 93, 103]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 118 schedule 4932 (start 21) gridOrder247 := runOrder247

theorem grid : Lift.gate 118 15 21 frame split 40336
    (Carrier.stop 118 schedule gridOrder247) = true := by decide +kernel

theorem entered : Lift.Entry rule 40336 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-12,39,36⟩ 117 21 40336
    (Carrier.stop 118 schedule gridOrder247) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40336 ≤ 117 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 40336 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 107 [9, 20, 31, 42, 53, 63, 67, 68, 69, 71, 73, 74, 77, 78, 80, 81, 83, 84, 85, 86, 89, 92, 93, 103]

theorem transferred : RawEntry witness split 40336 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 40336 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 40336 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=40336) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (40336+i)) 812 (-2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=40336) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 117 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40336 frame ∧
      Highway (fun i => orbit v (40336+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=117) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order247
