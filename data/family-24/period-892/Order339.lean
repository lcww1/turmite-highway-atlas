import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder339 120 0xb00c00d00000000100200000100200300400000100000100000100200000000000100000100200000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 12 "" 16384 2039
#last_grid gridOrder339 runOrder339

namespace Order339
def rule := Lift.literal 119 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 98, 99, 100, 103, 105, 107, 112, 115, 116]
def split : Second.Split 10 := ⟨4,5,1,3,3,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00c00d00000000100200000100200300400000100000100000100200000000000100000100200000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 120 schedule :=
  Lift.checked (k:=119) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 98, 99, 100, 103, 105, 107, 112, 115, 116]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=119) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 98, 99, 100, 103, 105, 107, 112, 115, 116]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 120 schedule 2039 (start 12) gridOrder339 := runOrder339

theorem grid : Lift.gate 120 13 12 frame split 17023
    (Carrier.stop 120 schedule gridOrder339) = true := by decide +kernel

theorem entered : Lift.Entry rule 17023 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-16,21,28⟩ 119 12 17023
    (Carrier.stop 120 schedule gridOrder339) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 17023 ≤ 119 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 17023 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 116 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 98, 99, 100, 103, 105, 107, 112, 115, 116]

theorem transferred : RawEntry witness split 17023 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 17023 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 17023 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=17023) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (17023+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=17023) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 119 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 17023 frame ∧
      Highway (fun i => orbit v (17023+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=119) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order339
