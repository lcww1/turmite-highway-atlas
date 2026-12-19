import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder383 136 0xb00c00d00000100000100200300400000000100000100200000000100000100200300400000100200000100000000000000100000000100200000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 16 "" 16384 3209
#last_grid gridOrder383 runOrder383

namespace Order383
def rule := Lift.literal 135 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 101, 103, 104, 105, 106, 108, 111, 116, 118, 119, 122, 124, 125, 130, 132]
def split : Second.Split 10 := ⟨4,1,1,3,7,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00c00d00000100000100200300400000000100000100200000000100000100200300400000100200000100000000000000100000000100200000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 136 schedule :=
  Lift.checked (k:=135) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 101, 103, 104, 105, 106, 108, 111, 116, 118, 119, 122, 124, 125, 130, 132]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=135) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 101, 103, 104, 105, 106, 108, 111, 116, 118, 119, 122, 124, 125, 130, 132]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 136 schedule 3209 (start 16) gridOrder383 := runOrder383

theorem grid : Lift.gate 136 13 16 frame split 24939
    (Carrier.stop 136 schedule gridOrder383) = true := by decide +kernel

theorem entered : Lift.Entry rule 24939 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-16,25,31⟩ 135 16 24939
    (Carrier.stop 136 schedule gridOrder383) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24939 ≤ 135 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24939 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 132 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 101, 103, 104, 105, 106, 108, 111, 116, 118, 119, 122, 124, 125, 130, 132]

theorem transferred : RawEntry witness split 24939 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24939 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24939 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=24939) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24939+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=24939) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 135 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24939 frame ∧
      Highway (fun i => orbit v (24939+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=135) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order383
