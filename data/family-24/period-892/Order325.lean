import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder325 111 0xb00c00000100200000000100000100200300400500600000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 1814
#last_grid gridOrder325 runOrder325

namespace Order325
def rule := Lift.literal 110 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 102, 104, 105, 108]
def split : Second.Split 10 := ⟨3,2,6,4,6,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xb00c00000100200000000100000100200300400500600000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 111 schedule :=
  Lift.checked (k:=110) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 102, 104, 105, 108]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=110) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 102, 104, 105, 108]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 111 schedule 1814 (start 21) gridOrder325 := runOrder325

theorem grid : Lift.gate 111 13 21 frame split 18253
    (Carrier.stop 111 schedule gridOrder325) = true := by decide +kernel

theorem entered : Lift.Entry rule 18253 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-15,30,27⟩ 110 21 18253
    (Carrier.stop 111 schedule gridOrder325) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18253 ≤ 110 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18253 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 108 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 102, 104, 105, 108]

theorem transferred : RawEntry witness split 18253 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18253 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18253 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=18253) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18253+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=18253) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 110 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18253 frame ∧
      Highway (fun i => orbit v (18253+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=110) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order325
