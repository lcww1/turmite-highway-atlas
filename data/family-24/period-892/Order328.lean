import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder328 110 0xb00c00d00e00f01001101201301401501600000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 1882
#last_grid gridOrder328 runOrder328

namespace Order328
def rule := Lift.literal 109 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97]
def split : Second.Split 10 := ⟨3,2,9,4,6,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xb00c00d00e00f01001101201301401501600000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 110 schedule :=
  Lift.checked (k:=109) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=109) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 110 schedule 1882 (start 21) gridOrder328 := runOrder328

theorem grid : Lift.gate 110 13 21 frame split 18869
    (Carrier.stop 110 schedule gridOrder328) = true := by decide +kernel

theorem entered : Lift.Entry rule 18869 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-15,30,27⟩ 109 21 18869
    (Carrier.stop 110 schedule gridOrder328) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18869 ≤ 109 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18869 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 98 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97]

theorem transferred : RawEntry witness split 18869 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18869 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18869 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=18869) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18869+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=18869) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 109 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18869 frame ∧
      Highway (fun i => orbit v (18869+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=109) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order328
