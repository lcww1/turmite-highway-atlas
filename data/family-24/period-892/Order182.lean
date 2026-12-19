import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder182 147 0xb00000100000100000100000100200300400000000000100000000000000100200000000100000100200000100200300000000100200000100200300400000100000000100000100200000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 3469
#last_grid gridOrder182 runOrder182

namespace Order182
def rule := Lift.literal 146 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 118, 121, 123, 124, 127, 128, 129, 130, 132, 133, 134, 139, 141, 143, 145]
def split : Second.Split 10 := ⟨6,1,4,1,7,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00000100000100000100000100200300400000000000100000000000000100200000000100000100200000100200300000000100200000100200300400000100000000100000100200000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 147 schedule :=
  Lift.checked (k:=146) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 118, 121, 123, 124, 127, 128, 129, 130, 132, 133, 134, 139, 141, 143, 145]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=146) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 118, 121, 123, 124, 127, 128, 129, 130, 132, 133, 134, 139, 141, 143, 145]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 147 schedule 3469 (start 21) gridOrder182 := runOrder182

theorem grid : Lift.gate 147 13 21 frame split 28699
    (Carrier.stop 147 schedule gridOrder182) = true := by decide +kernel

theorem entered : Lift.Entry rule 28699 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-16,33,32⟩ 146 21 28699
    (Carrier.stop 147 schedule gridOrder182) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28699 ≤ 146 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28699 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 145 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 118, 121, 123, 124, 127, 128, 129, 130, 132, 133, 134, 139, 141, 143, 145]

theorem transferred : RawEntry witness split 28699 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28699 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28699 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28699) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28699+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28699) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 146 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28699 frame ∧
      Highway (fun i => orbit v (28699+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=146) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order182
